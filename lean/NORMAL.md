# What contracts on the ring, and what the triad can balance

The [response paper](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/response.tex#L43) gives two linear blocks at a homogeneous fixed circle. The proofs start at those blocks. They do not infer a nonlinear basin of attraction or the behaviour of a noisy trajectory.

## The finite ring

[Contraction.lean](TriOctagon/Contraction.lean) uses the complete signed Fourier basis in [Spectrum.lean](TriOctagon/Spectrum.lean). The squared norm of a perturbation equals the ring length times the sum of its squared coefficient magnitudes. The normalization in `parseval` matches the forward transform here.

For $h_j=4\sin^2(\pi j/n)$ the two multipliers are

$$
m_a(j)=1-2\varepsilon k-gh_j,\qquad
m_\phi(j)=(1-gh_j)(1-3\lambda h_j).
$$

`normal_test` proves necessity by testing a single mode and sufficiency by summing every mode. The radial test uses all indices. The phase test omits just the common rotation, whose multiplier is one. The complexified blocks keep the same squared norm on real inputs. The second coefficient of `phase` is the native $\lambda$.

## The weighted triad

[Balance.lean](TriOctagon/Balance.lean) and [Quotient.lean](TriOctagon/Quotient.lean) use the paper's **effective** $\ell=3\lambda$ for the kick. `entry_from_stages` computes a cross entry directly from the weighted prestage followed by the kick. `cycle` constructs the positive diagonal weights. `factorization` checks the full [obstruction polynomial](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/response.tex#L158) after clearing denominators. `local_balance` obtains the signs by continuity at the strictly stable equal triad.

The [two-dimensional transverse problem](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/spectral.tex#L23) uses the differences $(x-z,y-z)$. These coordinates remove a common shift even when the Euclidean sum-zero plane is not invariant. For the quotient generator with entries $A,B,C,D$, an explicit symmetric weight with entries $w,z,v$ has $w>0$, $wv-z^2>0$ and $wB+zD=zA+vC$. Here $z$ denotes the cross entry of the weight. Lean checks

$$
 w^2\Delta=[w(A-D)+2zC]^2+4(wv-z^2)C^2 .
$$

Consequently the generator discriminant is nonnegative, with equality exactly at equal radii. The final response can also have a repeated root when a scalar multiplier degenerates. `roots` handles these cases without dividing by that multiplier. With $(a,b,c)=(1,2,3)$ and $g=\ell=1/10$, `unbalanced` exhibits failure of positive diagonal balance while both transverse roots remain real.

## General positive metrics

[Metrics.lean](TriOctagon/Metrics.lean) proves the [finite real criterion](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/NATIVE_RESPONSE_GEOMETRY/manuscript/spectral.tex#L4) for any real square matrix $J$. It allows a symmetric positive definite $G$ with $GJ=J^T G$ exactly when there is an invertible real $T$ with $TJ=DT$ for a real diagonal $D$. Given $G$, its positive square root conjugates $J$ to a real symmetric matrix and the spectral theorem provides the coordinates. In the reverse direction, take $G=T^T T$. The columns of $T^{-1}$ are the eigenvectors. This permits repeated eigenvalues and requires a full eigenbasis.
