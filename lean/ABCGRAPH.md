# ABC-01 · From the slaved onset to the repaired trap

[The local five-coordinate branch](ONSET.md) now exists independently of all 128 patch records. [The divided centre](M2GERM.md) also has a right derivative in μ. The continuation to the remote endpoint is a separate question.

[The connection theorem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/main.tex#L365) concerns the selected alternating family with \(\epsilon=1/20\), \(g=1/5\), the paper's three wells and \(\lambda=(1+1/m_1)/9+\mu\). The critical data come from the exact M2 host. The host at \(\mu=0\) is the collapse point of this family. The alternating cycles have positive \(\mu\).

**Status is partial.** [ABCClose](TriOctagon/ABCClose.lean) gives `ABC.certified` and `ABC.from_estimates`. Lean derives the full graph, its positive-parameter analyticity, its normalized onset limit and its M3 identity **provided that the primitive enclosures in `Raw u` hold**. All 128 tests and 127 joins have Lean proofs of their arithmetic. The remaining work is to prove that those primitive intervals enclose the values and derivatives of the actual divided residual. A successful branch test in the original software and a Lean proof of those enclosures are separate results.

Run `lake build TriOctagon.ABCConnection TriOctagon.ABCMixed` in the Lean project. All definitions here are under `TriOctagon.ABC`.

## Which equation is being solved?

[ABCChart](TriOctagon/ABCChart.lean) divides the actual native quotient exchange equation \(q(z)=Hz\). In paper coordinates \(t=\mu/\nu,\ a=\sqrt t,\ \xi=tX,\ \eta=a(e+tye_\perp)\). The divisors are \(t\) for the first three residual coordinates and \(a^3\) for the last two. `projection_chart` gives \(e^T\eta=a\). [ABCInverse](TriOctagon/ABCInverse.lean) proves both inverse identities with positive \(\mu,\nu\) or positive projection as appropriate.

At zero [ABCAtZero](TriOctagon/ABCAtZero.lean) specifies the affine Taylor equation in §5. [ABCMixed](TriOctagon/ABCMixed.lean) proves that the change of the M2 cubic jet with amplitude displacement is exactly affine, including the mixed term. `mixed_exact` works for any provided Taylor input with \(w/2=X\). [ABCGerm](TriOctagon/ABCGerm.lean) uses the exact slaved jet, projects its cubic and places the resulting five-coordinate point within **one quarter of a patch radius** of the first center. [ABCOnset](TriOctagon/ABCOnset.lean) proves that point solves the limiting equation. The real part is \(w_R/2\), the transverse coordinate uses \(1-m_2/m_1\), and \(\nu_0=c_{\rm nf}/(9m_1)\). [M2Centre](TriOctagon/M2Centre.lean) now proves the actual right limit of the divided residual at that point from the native update.

## What the integer tests check

[ABCRecords](TriOctagon/ABCRecords.lean) transcribes [the submitted connection certificate](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/data/CONNECTION_CERTIFICATE.json). [ABCFrame](TriOctagon/ABCFrame.lean) uses a unit sup ball in radius coordinates. For \(r=(5,5,6,10,1)/10000\) and \(D=\mathrm{diag}(r)\), the paper's vector is \(Dx\). The residual retains its original output units.

| Field | Exact transcription rule |
|---|---|
| `c` | Multiply \(D^{-1}\mathrm{center}\) by \(3\cdot10^{20}\). All entries are integers. |
| `A` | Take the floor of \(10^{19}D^{-1}A_{\rm source}\) entrywise. This is a chosen preconditioner, whose quality is tested afterward. |
| `J` | Multiply `state_derivative` on the right by \(D\). Round lower endpoints down and upper endpoints up on the \(10^{-18}\) grid. |
| `mid`, `slope` | Apply the same outward rounding directly to `center_residual` at the midpoint and `parameter_derivative` at the center. |

The source decimals and rational strings were interpreted as fractions during transcription. Lean checks the resulting constants, without parsing the upstream JSON. [ABCTests](TriOctagon/ABCTests.lean) evaluates the integer inequalities via kernel reduction. [ABCReal](TriOctagon/ABCReal.lean) and [ABCBox](TriOctagon/ABCBox.lean) convert them into sup-norm bounds for \(N_\mu(x)=x-A R_\mu(x)\).

* The derivative defect is at most \(0.614\). The preconditioned midpoint residual is at most \(10^{-4}\), and the preconditioned parameter derivative at the center has norm at most \(9650\).
* The parameter half-width \(1/51200\) puts center motion below \(0.19\). The corresponding closed unit ball maps into itself and has a unique zero. Its distance from its own center is less than \(1/2\).
* [ABCGlue](TriOctagon/ABCGlue.lean) checks adjacent center distances at most \(0.35\). At a join the first root therefore belongs to the neighboring uniqueness ball. This proves root identity directly for every join without using the separately stored connector derivatives or the source's pass flags.
* The two optional smaller residual tests also pass. [ABCEnd](TriOctagon/ABCEnd.lean) gives a forward reconstruction under the additional endpoint residual enclosure. The main theorem uses an independent endpoint proof below.

## Identification and regularity

[ABCLive](TriOctagon/ABCLive.lean) uses positive real input components and the exchange equation to rule out a vanishing prestage site or gauge at a root. [ABCSmooth](TriOctagon/ABCSmooth.lean), [ABCImplicit](TriOctagon/ABCImplicit.lean) and [ABCAnalytic](TriOctagon/ABCAnalytic.lean) give real analytic local extensions at every positive parameter, including joins and the right endpoint. A triple-angle identity avoids taking derivatives across cuts of a complex argument.

[ABCTerminal](TriOctagon/ABCTerminal.lean) maps the independently derived physical endpoint estimate back into patch 127. The exact repaired trap and its uniqueness theorem identify the endpoint in the given positive parity. `terminal_strip` identifies the same family throughout the previously proved terminal strip.

`ABCConnection` proves the graph has the M2 normalized limit and \(a^2/\mu\to9m_1/c_{\rm nf}\). Every positive exchange germ with that limit agrees eventually. `identify_local` also accepts the alternative M2 premise of local uniqueness in any neighborhood of the host. State uniqueness away from the germ is confined to the tested regions. Root-equation contraction alone implies no dynamical attraction or uniform basin for the full corridor.

## Why no separate continuity input is needed

The contraction comparison in [ABCGlue](TriOctagon/ABCGlue.lean) holds the state fixed at a zero while the parameter changes. This requires continuity at that zero alone.

* For positive \(\mu\), [ABCRoot](TriOctagon/ABCRoot.lean) derives the real-part and scale bounds directly on a patch before assuming any graph. The exchange equation then excludes a zero pre-synchronization channel and a zero gauge anchor. This gives smooth dependence at the root.
* At zero the state derivative estimate gives a strict contraction. The explicit M2 solution lies inside the patch, so any root there must be that point. The [native expansion](M2SERIES.md) establishes its right limit. The argument makes no continuity assertion at arbitrary off-branch points of the onset face.

## Remaining formal inputs

[ABCBox.Estimates](TriOctagon/ABCBox.lean) requires three enclosures on each interval \([i/25600,(i+1)/25600]\). These are the raw midpoint residual, the parameter derivative at the center over the interval and the state derivative throughout the ball and interval. The first interval includes the affine value at zero. The arithmetic tests prove the consequences of those bounds. Deriving the bounds themselves from the [divided expressions](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_ALTERNATING_BRANCH_CONNECTION_COMPANION/publication/v0.1/evidence/branch/submitted/scripts/model.py) still requires validated remainder bounds throughout those boxes.
