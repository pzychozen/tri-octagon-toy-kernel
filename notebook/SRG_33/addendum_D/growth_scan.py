"""Finite FP64 comparison. The separate proof uses no GPU sums.
Run with --gpu on a local double-precision OpenCL device.
"""
import csv, math, sys
import numpy as np

J=32768
M=60000
N=2**24
anchors=list(range(20000,70001,250))
source=r"""
#pragma OPENCL EXTENSION cl_khr_fp64 : enable
__kernel void ordinates(__global double2 *out) {
    int i=get_global_id(0);
    double j=32768.0+i, a=log(j), t=6.2831853071795864769*j;
    // The corrected trial has g(log(g)-1)=j and gamma=2*pi*g.
    double w=a-1.0-log(a);
    for(int r=0;r<6;r++) w-=(w+log(w)-(a-1.0))*w/(w+1.0);
    double2 q=(double2)(t/a,t/w);
    out[i]=q*q;
}
__kernel void block(__global const double2 *gamma2, __global const double *anchor,
                    __global double2 *result) {
    int i=get_global_id(0), n=get_global_size(0), s=get_global_id(1);
    int lid=get_local_id(0);
    double x=anchor[s];
    double2 sum=(double2)(0.0,0.0);
    for(int r=0;r<32;r++) sum+=(2*x)/(x*x+gamma2[i+n*r]);
    __local double2 v[256];
    v[lid]=sum; barrier(CLK_LOCAL_MEM_FENCE);
    for(int d=128;d>0;d>>=1) {
        if(lid<d) v[lid]+=v[lid+d];
        barrier(CLK_LOCAL_MEM_FENCE);
    }
    if(!lid) result[s*get_num_groups(0)+get_group_id(0)]=v[0];
}
"""
def cpu(test):
    # Independent Newton solve on the ordinate itself, followed by pairwise reduction.
    j=np.arange(J,J+32768,dtype=np.float64)
    g=1.5*j/np.log(j)
    for _ in range(7):
        g-=(g*(np.log(g)-1)-j)/np.log(g)
    assert np.max(abs(g*(np.log(g)-1)-j)/j)<2e-15
    sq=(2*np.pi*np.stack([j/np.log(j),g],axis=1))**2
    return np.array([(2*x/(x*x+sq)).sum(axis=0) for x in test])

def run():
    import pyopencl as cl
    gpu=next(d for p in cl.get_platforms() for d in p.get_devices(device_type=cl.device_type.GPU) if d.double_fp_config)
    ctx=cl.Context([gpu])
    queue=cl.CommandQueue(ctx,properties=cl.command_queue_properties.PROFILING_ENABLE)
    print(gpu.name,'FP64, PyOpenCL',cl.VERSION_TEXT,'NumPy',np.__version__)
    pr=cl.Program(ctx,source).build()
    ordinates,block=pr.ordinates,pr.block
    def launch(n,test):
        flags=cl.mem_flags
        g=cl.Buffer(ctx,flags.READ_WRITE,n*16)
        times=[ordinates(queue,(n,),None,g)]
        data=[]
        for i in range(0,len(test),16):
            xs=np.asarray(test[i:i+16],dtype=np.float64)
            x=cl.Buffer(ctx,flags.READ_ONLY|flags.COPY_HOST_PTR,hostbuf=xs)
            sums=np.empty((xs.size,n//8192,2),dtype=np.float64)
            out=cl.Buffer(ctx,flags.WRITE_ONLY,sums.nbytes)
            times.append(block(queue,(n//32,xs.size),(256,1),g,x,out))
            cl.enqueue_copy(queue,sums,out).wait()
            data.append(sums.sum(axis=1))
        print(n,'indices',len(test),'anchors, kernel seconds',sum(t.profile.end-t.profile.start for t in times)*1e-9)
        return np.concatenate(data)
    test=[20000,32500,42000,65536,70000]
    err=abs(launch(32768,test)-cpu(test)).max()
    print('CPU comparison max error',err)
    assert err<5e-13
    res=launch(N,anchors)
    print('Term evaluations',len(anchors)*2*N)
    rows=[]
    for x,(old,trial) in zip(anchors,res):
        # A smooth reference curve only. No assertion of equality with xi'/xi.
        ref=math.log(x/(2*math.pi))/2+7/(4*x)+1/(48*x**2)
        t=((2*x-3)/(2*x+3))**M
        oldtest=old*(1-t)**2-ref*(1+t)**2
        rows.append((x,old,trial,ref,oldtest))
    with open('gpu.csv','w',encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['x','D_partial','smooth_partial','arithmetic_asymptotic','D_window_score'])
        for x,*vals in rows:w.writerow([x]+[format(v,'.13g') for v in vals])
    for i in (0,56,88,120,200):print('probe',*rows[i])
    print('best window score',max(rows,key=lambda row:row[-1]))
    print('D partial above reference',sum(row[1]>row[3] for row in rows))
    print('smooth partial above reference',sum(row[2]>row[3] for row in rows))
    print('D score positive at',sum(row[-1]>0 for row in rows),'anchors')
    print('First partial D crossing on grid',next(row[0] for row in rows if row[1]>row[3]))
    assert rows[88][0]==42000 and rows[88][-1]>0
    print('PASS. Exploratory truncated sums. See finite_window.py for the rigorous comparison.')
if __name__=='__main__':
    if '--gpu' in sys.argv:run()
    else:print('CPU sample only',cpu([42000]))
