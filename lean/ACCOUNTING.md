# What the stored scalars determine

[Accounting.lean](TriOctagon/Accounting.lean) adds four tests of the model boundaries. Run `lake build TriOctagon.Accounting`. All four claim links are partial. The tests derive consequences of chosen laws and give narrow counterexamples. They neither select a physical carrier nor change the recurrence.

## Which mass is being calibrated?

[GM01 inheritance](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/evidence/GM01/GRAVITY_AND_MAGNETISM.md#L71) distinguishes the fixed geometry, transport, and the positive SRG product. For fixed \(K,c>0\), a positive mass \(M\) determines exactly one product \(q=(Mc^2/K)^2\). For the **same** positive native intensity \(I\), both calibration choices \(M=I\) and \(M=2I\) admit this correspondence with different products. A rule connecting a native preparation to \(q\) requires additional information. See [the mass-shell proof](TriOctagon/MassShell.lean) for the original correspondence.

[GM01 external laws](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/02_fields.tex#L23) use frozen mass and a rotating dipole. Given a potential gradient, field differential \(G\), translation \(v\) and instantaneous rotation \(\omega\), the variation of \(m\Phi-a\cdot B\) is
\[
m\nabla\Phi\cdot v-a\cdot Gv-(a\times B)\cdot\omega.
\]
In a nonzero gradient \(g\), the adopted equation \(m_i A=-m_p g\) with \(m_i>0\) gives \(A=-g\) exactly when \(m_i=m_p\). This does not determine equality to the gravitational source mass. The [static equations](STATICFIELD.md) have their own premises.

## What can be recovered from a storage value?

[GM03 feedback](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/GRAVITY_MAGNETISM_SOURCE_CORRESPONDENCE/publication/v0.1/manuscript/03_feedback.tex#L17) uses a real store coordinate \(h\), energy \(Sh^2/2\), and gain \(s=h\) after unloading. For a common current state \(x\) and nonzero native displacement \(y-x\), the map \(s\mapsto x+s(y-x)\) is injective. Thus two opposite unit store coordinates agree in energy but differ in their next state. No predictor using only the current state and that energy can work over the full signed domain. The argument does not assert that both signs occur on one positive branch. With known \(S>0\) and a positive sign convention, the energy determines \(h\).

[GM05 scope](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/DIPOLE_FIELDS_PASSIVE_LOOP_READOUT/publication/v0.1/manuscript/05_scope.tex#L43) leaves the source of launch work and the receiving law open. For \(L>0\) and nonzero launch amplitude, conservation in a closed two-term account forces a donor decrease exactly equal to the launch cost. Reversing the launch preserves that cost. A cost-only decoder cannot recover the signed launch, although the specified signed contour observable can distinguish the preparations. The proof supplies neither the donor nor an input rule for a receiving triad.
