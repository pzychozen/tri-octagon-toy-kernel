# NGI 07 · Position, precision and repeated edits

**Moving halfway from the midpoint to the proportional bearing cut the mean change in initial gain roughly in half.** It admitted 438 guarded first corrections on the original layouts and 416 on NGI 06 fresh. Full proportional placement admitted 434 and 408. An eight-bit width can work well if the outer clock retains a precise local readout. Rounding the map orientation can undo that benefit.

This is an independent angular calculation for the [NGI 07 handoff](../NGI_07.md). It starts from the feasible lesson arcs, assumes exact enrollment and measures normalized projections. The live experiment separately tests learning, oscillator evolution and the gate. The width here is a number delivered to a controller.

## Frozen placement

Use the handoff's primary arc $(p,h)$ and later arc $(p+s,k)$ with signed unwrapped displacement $s$. Interpolate the ordinary overlap midpoint and the proportional point by fraction $f$. Relative to $p$ the encoded position is

$$
y=(1-f)\frac{\max(-h,s-k)+\min(h,s+k)}2+f\frac{hs}{h+k}.
$$

Both endpoints lie inside the overlap, so their blend also lies inside it. For fixed $h,k$, let $b=fh/(h+k)$ and $d=|h-k|$. Over $|s|\le d$ the slope is $b$ when $k>h$ and $b+1-f$ otherwise. Beyond $d$ it is $b+(1-f)/2$. [The decoder](angles.mjs) inverts those two straight segments with the correct sign. Since $h\ge30°$ and $k\le90°$, the inverse slope never exceeds $4/f$ in one primary sector.

The [development sweep](choose.mjs) used only the original 64 layouts. Over fractions 1/8 through 1 in steps of 1/8, choose the smallest fraction with inverse slope at most 8, all 512 feasible unbounded edits and at least as many guarded edits as full proportional placement. The slope budget is a design choice. A smaller fraction can be very sensitive where the midpoint is flat. The [frozen choice](frozen.json) was **1/2**. The [held-out evaluation](test.mjs) used NGI 06 fresh, distinct from the new layouts in the handoff. Each bank has 512 histories, two choices of reversal per history, 512 feasible requests and 512 infeasible requests.

| [Clean projections](clean.json) | Original half | Original full | Fresh half | Fresh full |
|---|---:|---:|---:|---:|
| Histories with changed bearing | 256 | 256 | 512 | 512 |
| Weakest initial margin in degrees | 0.00793 | 0.00793 | 0.04490 | 0.03549 |
| Mean absolute gain change over all four inputs | 0.01523 | 0.03029 | 0.01992 | 0.03943 |
| Largest absolute gain change | 0.07737 | 0.15795 | 0.10252 | 0.21028 |
| Unbounded edits accepted | 512 | 512 | 512 | 512 |
| Highest unbounded aspect | 4803.75 | 5445.51 | 1169.15 | 1184.35 |
| Aspect ≤9 | 478 | 470 | 458 | 458 |
| Aspect ≤9 and all signs guarded by 5° | 438 | 434 | 416 | 408 |
| Refusals with both guard and cap | 586 | 590 | 608 | 616 |

The ordinary NGI 06 midpoint with both endpoint references admitted 438 and 422 guarded edits. These counts describe this particular planner and these layouts. The tolerance of the *initial* bearing can be much narrower than the guard imposed at edit time.

## Robust interval from uncertain measurements

If measured outer bearing $m$ has error at most $e_m$ and half-width $k$ has error at most $e_k$, decline when the outer error band touches a primary sector boundary or $k-e_k\le0$. Within one sector, the decoded displacement $s$ increases in $m$. At fixed $m$ it satisfies $|\partial s/\partial k|\le1$. On each central segment the magnitude is at most $|s|/(h+k)$. On the outer segments it is a weighted average of that quantity and 1. Continuity joins the segments. Thus as $k$ grows the lower edge can only decrease and the upper edge can only increase.

The exact common interior for rectangular uncertainty has lower edge from decoding $(m+e_m,k-e_k)$ and upper edge from $(m-e_m,k-e_k)$ on the same unwrapped branch. Decline an empty interval, then apply the usual 5° margin. **For uncertain timing alone, take the smallest possible half-width and decode once.** The bound assumes the true measurement lies inside the stated error box. It provides no check against an arbitrary false signal.

Round $m$ on a full-circle grid of $2^b$ phases and $k$ on $2^b$ values from 0 to 90° including endpoints. Use half a grid step for each error bound. In the following tests quantization affects the constraint decoder. Current primary gains and the orientation used to place the map stay precise. Entries give original / fresh counts for half placement.

| Bits on each local measurement | Ordinary accepted | Ordinary accepted missing 5° guard | Robust accepted | Robust refusals |
|---|---:|---:|---:|---:|
| 4 | 374 / 334 | 82 / 76 | 116 / 156 | 908 / 868 |
| 8 | 440 / 414 | 2 / 14 | 422 / 394 | 602 / 630 |
| 12 | 438 / 416 | 2 / 2 | 438 / 410 | 586 / 614 |
| 14 | 438 / 416 | 0 / 2 | 438 / 416 | 586 / 608 |

Every robust acceptance retained the guard. Applying the rounded 12-bit outer angle to the map itself caused **every** one of the 438 / 416 ordinary accepted edits to miss the $10^{-9}$ gain criterion. The ideal controller can avoid that explicit angle by using precise current gains. [All precision settings](precision.csv) and [first errors](first-errors.json) include single-channel controls. Zero bits in file fields means unquantized.

## Recovering the local direction from current gains

The two known primary directions already supply enough measurements if the map and normalized gains are available. Write $V=[TX/\|TX\|,TY/\|TY\|]$, $U=[X,Y]$ and $g$ for the two current gains. Then $C=(V^T)^{-1}g$ is the local unit direction. Normalize it after rounding. Reflect across it using $H=2CC^T-I$. With $j$ the requested index, choose $\epsilon=-1$ for X and $+1$ for Y and set

$$
T_{\rm new}=HV\,\operatorname{diag}(\epsilon\sqrt r,-\epsilon/\sqrt r)\,U^{-1}.
$$

Reflection fixes the projection onto $C$. The opposite signs of the two scales reverse one gain, and the two orientation reversals preserve the determinant sign. [The editor](reflect.mjs) needs no separate measurement before the map or comparison between clocks. This reconstruction does require accurate knowledge of the current map and gains. It cannot distinguish a slipped actual bearing from a different legitimate one.

With the supplementary angle rule, $|V_1\cdot V_2|=1/2$. If both gain errors are bounded by $\eta$, the inferred vector before normalization differs from $C$ by at most $2\eta$ because the least singular value is $1/\sqrt2$. The direction error is at most $e=\arcsin(2\eta)$. Two reflections whose axes differ by $e$ differ in direction by at most $2e$ on a unit vector. The gain error is at most $2\sin(e)=4\eta$ per write. The planner allows for $e$ at decoding and adds $9e$ to its angular guard because mapping a direction by $T^T$ magnifies angle by at most the aspect.

[Mixed requests](mixed.mjs) ran eight attempts per history and starting index in the order $j,i,j,i,i,j,j,i$ with $i=1-j$. A refusal leaves the map unchanged. There were 8,192 attempts on each bank. With half placement and eight-bit width, exact gains supported 3,156 / 2,992 writes. All accepted writes passed the guard and gain tests. At 32 bits per gain, every individual edit again passed, yet the largest cumulative change in gain magnitude reached $2.42\times10^{-9}$. At 35 bits the largest observed drift was below $2.46\times10^{-10}$. A sufficient ideal arithmetic bound for eight writes is $32/(2^{35}-1)<10^{-9}$ under nearest rounding of gains to a grid including both ±1. This is a sufficient precision budget under fixed geometry and no other disturbances. [All mixed results](mixed.json) also include lower precision failures.

## Reproduce

From this folder in Command Prompt use Node 24.24.0 and the original NGI 05, NGI 06 and toy checkout siblings.

```cmd
conda activate torment
node choose.mjs
node test.mjs
node mixed.mjs
```
