# When the product over atoms first counts twice

**A general result for the Hilbert progression · 1 January 2027**

[Paper III, §§3–4](https://github.com/pzychozen/tri-octagon-toy-kernel/blob/683f95f26178e7fa10770b9cc77756997728e376/notebook/SRG_33/sharing/paper_III.tex#L121-L176) determines the first product with two unordered nonunit splits. The next question concerns the first failure of unique factorization. The distinction matters when the smallest nonunit is prime as an ordinary integer.

## Counting conventions

Fix an integer \(k\ge2\). Let \(H_k=\{1+ki:i\ge0\}\), \(d=1+k\), and let \(A_k\) consist of its nonunit atoms. Use \(x_n=n^{-s}\), with the formal rule \(x_m x_n=x_{mn}\). Put
\[
 D_k=\sum_{n\in H_k}x_n,\qquad
 F_k=\prod_{a\in A_k}(1-x_a)^{-1},\qquad
 K_k=D_k/F_k.
\]
Each coefficient of \(F_k\) counts unordered multisets of atoms. Factorizations exist by strict descent. Every displayed series identity may be read coefficientwise, since only divisors of a fixed integer contribute. The original sum and the free product also converge absolutely for \(\Re s>1\), by comparison with the ordinary sum over all integers. Write \(G_k\) for the first **squared** shared height and \(N_k\) for the first index where the coefficient of \(F_k\) exceeds one. Neither is a rank.

## The first duplicated coefficient

For \(k=2\) the ordinary odd primes give unique factorization, so there is no \(N_2\). For every \(k\ge3\),
\[
 \boxed{N_k=\min_{\substack{2\le r\le t<k\\ rt\equiv1\bmod k}}
                  rt(k+r)(k+t).}
\]
The pair \((r,t)\) is unique. The coefficient at \(N_k\) is exactly two. The only unordered nonunit splits, both into atoms, are
\[
 \{rt,(k+r)(k+t)\},\qquad\{r(k+t),t(k+r)\}.
\]
Their diameter gap is \(k^2\), hence their radius gap is \(k^2/2\). There are exactly three ordered starts if \(r=t\), and four otherwise. In particular \(K_k\) starts with \(1-x_{N_k}\).

**Upper bound and existence.** The inverse pair \(r=t=k-1\) is always available. For any candidate, all four displayed sides belong to \(H_k\). Refine each split to an atom multiset. The gcd of \(rt\) with either side of the second split is respectively \(r\) or \(t\), since both are coprime to \(k\). These gcds are below \(d\). Thus no atom refining \(rt\) can occur on the second side of the comparison. The two multisets differ.

**Lower bound.** Let \(n=N_k\). Two distinct atom multisets for \(n\) have no atom in common, since cancellation would give a smaller example. Choose an ordinary prime divisor of \(n\). In each multiset choose an atom divisible by it, giving distinct \(a,b\). Put
\[
 D=\gcd(a,b)>1,\qquad a=Du,\quad b=Dv,\quad n=Duvw.
\]
Here \(u,v\) are coprime and distinct. The last expression is integral since \(Duv=\operatorname{lcm}(a,b)\mid n\). Neither \(u\) nor \(v\) is 1, since divisibility between distinct atoms would factor the larger one, with quotient automatically in \(H_k\). The residue \(r_0\) of \(D\) is a unit modulo \(k\) and differs from 1 by irreducibility. The residues of \(u,v\) are both \(t_0=r_0^{-1}\) and \(w\equiv D\pmod k\). If \(w=D\), then \(n=ab\). Both chosen factorizations would have the complementary atom as their entire remainder, contradicting their distinction. Hence \(D,w\) are distinct, and so are \(u,v\). Using least positive residues gives
\[
 n=(Dw)(uv)\ge r_0(k+r_0)t_0(k+t_0).
\]
Swap the inverse residues for ordering if necessary. This proves equality with the minimum. Every such choice between different multisets must attain both inequalities. Hence the unordered pairs of ordinary factors are exactly \(\{D,w\}=\{r_0,k+r_0\}\) and \(\{u,v\}=\{t_0,k+t_0\}\).

**Comparison with geometry.** Paper III gives \(G_k=d(k+p)(k+q)\) for the closest ordinary factor pair \(pq=d,\ p\le q\). It also gives exactly two unordered splits there. Clearly \(G_k\le N_k\), since the minimizing inverse pair produces two distinct splits.

* If \(d\) is composite, \(2\le p\le q\le d/2<k\). Thus \((p,q)\) itself enters the minimum. This gives \(G_k=N_k\). Both first splits have only atoms by Paper III. Indeed the inner sides are below \(d^2\) and the outer long side lies strictly between \(d^2\) and \(d(2k+1)\), the first two products. Every atom multiset at \(G_k\) refines a split, so both have length two and exhaust the possibilities.
* If \(d\) is an ordinary prime, \(G_k=d^2(2k+1)\) has splits \(\{d,d(2k+1)\}\) and \(\{2k+1,d^2\}\). Since \(d\) is prime and \(2k+1<d^2\) is an atom, both refine only to \(d,d,2k+1\). Thus \(G_k<N_k\). No corner \(r,t,k+r,k+t\) of any candidate is divisible by \(d\), as all are below \(2d\) and none equals \(d\). Every regrouped side is below \(4k^2<(2k+1)^2\). A nontrivial splitting would require a factor \(d\), which is impossible. This proves atomicity of all four sides of every candidate in the prime case.

**No ties or hidden splits.** In either case, apply the lower-bound equality analysis to any two distinct multisets at \(N_k\). The chosen atoms \(Du,Dv\) have complementary sides \(vw,uw\). All four are atoms by the preceding argument. Thus each multiset has length two and their sums differ by
\[
 |(Du+vw)-(Dv+uw)|=|D-w||u-v|=k^2.
\]
Three distinct multisets would give three distinct real sums at the same pairwise distance, impossible. Every nonunit split refines to some multiset. Since all have length two, both sides must already be atoms. The outer split determines its smaller side \(rt\) and larger side \(k^2+k(r+t)+rt\), hence \(r+t\) and the unordered inverse pair. The outer split always contributes two orientations, while the inner one is balanced precisely when \(r=t\). This proves all claims. ∎

| \(k\) | \(G_k\) | \(N_k\) | Inverse pair | Ordered starts at \(N_k\) |
|---:|---:|---:|---:|---:|
| 4 | 225 | 441 | 3, 3 | 3 |
| 6 | 637 | 3025 | 5, 5 | 3 |
| 8 | 1089 | 1089 | 3, 3 | 3 |
| 10 | 2541 | 4641 | 3, 7 | 4 |
| 336 | 76431937 | 238918849 | 41, 41 | 3 |

At \(k=8\), \(9\cdot121=33^2\) gives two atom multisets, three ordered starts and one attained height. At \(k=336\), minimizing just \(rt\) would select \(5\cdot269=1345\). Minimizing the full product instead gives \(41^2\cdot377^2=15457^2\). The condition \(r=t\) at the first overcount can hold even when \(d\) is prime. For the first geometric event the corresponding condition is that \(d\) is square.

## The complete correction at step eight

Partition the odd ordinary primes into residue classes \(1,3,5,7\) modulo eight. The three nonidentity classes each have order two, and the product of any two distinct ones is the third. An atom is exactly one of the following.

* A single prime of class 1.
* A pair of primes in the same nonidentity class, allowing repetition.
* A triple containing one prime from each nonidentity class.

Indeed removing a class-1 prime, a same-class pair or a three-class triple leaves a member of \(H_8\) whenever the starting product belongs to \(H_8\). Any nonempty product with none of those subproducts has at most two distinct nonidentity classes appearing once each and cannot itself belong to \(H_8\).

For \(j=3,5,7\) write \(E_j\) and \(O_j\) for sums of squarefree monomials over primes of class \(j\), respectively even and odd in cardinality, with 1 included in \(E_j\). After removing all prime squares, membership requires that the three residual counts have the same parity. Canceling the independent class-1 and prime-square factors gives
\[
 \boxed{
 K_8=(E_3E_5E_7+O_3O_5O_7)
 \prod_{\substack{p<q\\p\equiv q\in\{3,5,7\}\bmod8}}(1-x_px_q)
 \prod_{\substack{p\equiv3,\ q\equiv5,\ r\equiv7\bmod8}}(1-x_px_qx_r).
 }
\]
The products here run over ordinary primes. Restricting to primes 3 and 11 gives \(K=(1+x_{33})(1-x_{33})=1-x_{1089}\). This single factor is exact on the restricted support. Already at 1881 the equality \(9\cdot209=33\cdot57\) needs another correction.

**Generating all relations.** Treat prime occurrences as temporarily labelled. The following moves suffice to connect any two atom multisets with equal product.

1. Re-pair two same-class pairs by swapping one occurrence from each.
2. Swap a prime in a triple with a same-class occurrence in a pair.
3. Replace two triples by three same-class pairs, or reverse that replacement.

Move 3 reduces the number of triples to zero or one. The parity of each class forces which outcome occurs. With one triple, move 2 makes its representatives canonical. For each class separately, move 1 creates any desired pairing successively. Class-1 primes are forced. Forgetting the temporary labels proves connectivity. These are moves on factorizations. Overlapping relations prevent counting their correction factors independently.

**Signed Euler exponents.** Define \(b_n\) by \(K_8=\prod_{n>1}(1-x_n)^{b_n}\) in the coefficientwise sense. Removing the first uncanceled term determines each integer exponent uniquely. A positive exponent is a numerator factor in this convention. The first degrees with exponent \(+1\) are \(1089,1881,3249,3465,4225,4257\). At \(3465\), \(9\cdot385=33\cdot105\) uses move 2. At \(11025\), \(105^2=9\cdot25\cdot49\) uses move 3.

The first exponent \(+2\) occurs at \(21945=3\cdot11\cdot19\cdot5\cdot7\). The first negative exponent is \(-1\) at \(62073=3^3\cdot11^2\cdot19\). To see the latter sign, restrict to \(3,11,19\) and put \(u=x_{33},v=x_{57},w=x_{209}\). Then \(K=(1+u+v+w)(1-u)(1-v)(1-w)\). Its \(u^2v\) term has coefficient \(+1\) and no product of two earlier nonconstant correction factors can contribute at that degree because their degrees are at least two in \(u,v,w\). No analytic continuation or infinite analytic Euler factorization of the correction is asserted.

**Both signs are unbounded, even for just three primes.** For \(a,b>0\) coprime, the integer \(n=33^a57^b=3^{a+b}11^a19^b\) is not a proper power. Hence its coefficient in \(\log K_8\) equals \(-b_n\). The three variables \(u,v,w\) have independent exponent vectors over the rationals, so the term \(u^av^b\) in the restricted logarithm comes only from \(\log(1+u+v+w)\). Expanding it gives the exact formula
\[
 b_{33^a57^b}=\frac{(-1)^{a+b}}{a+b}\binom{a+b}{a}.
\]
For \(b=1\) it alternates forever. For \(b=3\) and \(3\nmid a\), its magnitude is \((a+1)(a+2)/6\). Taking \(a=6j+1\) and \(a=6j+2\) shows unbounded growth in opposite directions. Thus a finite correction, or a correction made exclusively of numerator factors with nonnegative exponents, cannot work even on that three-prime support.

In fact \(b_{57\cdot1881^m}=-C_m\) for every \(m\ge1\), where \(C_m=\binom{2m}{m}/(m+1)\) is the Catalan number. Take \(a=m,\ b=m+1\). For odd \(m\), the choice \(a=m,\ b=m+2\) gives \(b_{57^2\cdot1881^m}=C_m(2m+1)/(m+2)>0\). This explains both signs by one three-prime calculation.

The same restriction applies at **every modulus \(k\ge3\)**. Take any three different ordinary primes \(p,q,r\equiv-1\bmod k\), which exist by [Dirichlet's theorem](https://dlmf.nist.gov/27.11#E11). Within their multiplicative support, membership again means even total prime count. Every divisor is still on this support, so the coefficient calculations there are unaffected by the other primes. Replace \(33,57,209\) by \(pq,pr,qr\) in the three-variable calculation. The full signed correction exponents for every such modulus are unbounded in both directions.

## Replay

The [standard-library checker](verify_atoms.py) verifies the two geometric splits at each computed minimum through \(k=1000\). It also performs an independent sieve up to that minimum for \(3\le k\le16\), and extracts then reapplies all correction exponents through 62073 at step eight. The finite results are in [results.txt](results.txt). Run in Command Prompt from this directory.

~~~cmd
conda activate torment
python -I -S -B verify_atoms.py
~~~
