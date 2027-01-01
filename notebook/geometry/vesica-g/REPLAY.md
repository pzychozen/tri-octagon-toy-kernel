# Replaying the geometry checks

[Manuscript](README.md) · [Offline lab](lab.html) · [Lean statements](../lean/modules/) · [Paper G](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex)

## Inputs

The [bounds](bounds.json) collect only the M2 host enclosure and three M3 receipts (`lambda_parameter`, `Up`, `HUp`). The source fields are `integer_interval_certificate.host_box` in `m2_accepted_certificate.json` and `values.exact_receipts` in `m3_accepted_support.json`. The replay reconstructs the host, multiplier, starting points, simultaneous updates and chart. The [control inputs](controls.csv) give 38 independent orientation tests.

## Run the numerical checks

From this directory, use Python 3.11 with `python-flint==0.9.0` and `mpmath==1.3.0`. Keep assertions enabled.

~~~sh
python -B enclose.py --all
python -B controls.py
python -B spectrum.py
python -B corridor.py
~~~

The first three scripts regenerate and compare each CSV without writing any files. They leave the supplied files unchanged. The comparison includes displayed decimal fields, which can vary across library versions. The [interval strip check](corridor.py) uses strict bounds before printing its result. The model and the proof of [first visits](First.md) stand separately from these numerical checks.

## Numerical checks


1. An mpmath root proposes a dyadic box. Directed Arb bounds check strict inclusion inside the M2 box. The host map has nonnegative derivatives with row sums below one throughout the proposal. Two opposite corners certify that the map sends the box into itself. The selected host is the fixed point there.
2. The amplitude matrix has eigenvalue one at the host. Its trace and the trace of its square recover the other two eigenvalues. The larger transverse eigenvalue fixes the phase coefficient, whose enclosure must lie inside the supplied receipt.
3. Cube each normalized complex prestage. Products with conjugates give the phase sines without angle subtraction. Check that every used prestage and every gauge anchor is nonzero. Rotate by the conjugate host projection divided by its norm.
4. Each visit requires ten positive distances to the five open coordinate intervals. Each prior tick needs at least one strict exclusion. For the conjugate box flip exactly the two imaginary coordinates, avoiding enlargement by a rounded outer receipt. Any unresolved inequality restarts the whole trajectory at higher precision. CSV margins and displayed scores are descriptive floats. All membership decisions precede conversion to floats.
5. The 513 positions under two intensity rules give 1,026 cases. Eight other labelled midstates appear at the end of visits.csv. All 38 supplied controls are also checked separately using commutation with complex conjugation. The 54 arithmetic examples give 53 distinct ratios and 105 distinct signed positions. Compute the exact inverse by $d=\sqrt{1-(3/50)/q}$, $|t|=\sqrt{4d/(1-d)}$. Only the displayed location is rounded.
6. For the uniform endpoint check, enclose the state set in $x+G[-1,1]^m$ in six real coordinates. Let $B$ be a box containing the centred error set. Enclose the Jacobian on $x+B$ by $J$ and take its midpoint matrix $L$. The mean value formula bounds the next error by
$$
 LG[-1,1]^m + (J-L)B + \big(F(x)-x_{\rm next}\big).
$$
Six fresh axis generators enclose the last two terms. The earlier generators retain their correlations. The derivative uses $d\arg v=\Im(dv/v)$ where the whole prestage box excludes zero. The smooth phase factors are independent of branch cuts. The same strict membership test covers the full propagated box. On $[1-2^{-25},1]$ the first two box visits are 198 and 199. On $[-1,-1+2^{-23}]$ they are 166 and 165, respectively, in the order $U_+,H(U_+)$. Exact rational inequalities and monotonicity place the positive and reflected prime-family positions there for $p\ge4$ billion and $p\ge1$ billion respectively.

The grid, orientation, corridor and browser results are distinct from the Lean proof of the two original first visits.
