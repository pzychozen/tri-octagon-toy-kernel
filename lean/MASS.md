# What survives grouping four labelled factors?

[MassShell.lean](TriOctagon/MassShell.lean) follows [SRG multiplication](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_MULTIPLICATION_MASS_SHELL/publication/v0.1/manuscript/SRG_MULTIPLICATION_MASS_SHELL_v0.1.tex#L145). This use of a product refers to multiplying positive scalars. The [six-channel product operator](PRODUCT.md) is a separate construction.

## Keeping both factors

At a fixed $q>0$, `splitPair` is an explicit equivalence. It carries $(a,b)$ with $ab=q$ to $(R,X)=((a+b)/2,(a-b)/2)$. Its inverse uses $(R+X,R-X)$. The proof that $R>|X|$ ensures both reconstructed factors are positive. The endpoint $q=0$ is outside the statement.

## Keeping only the grouped pair

For four positive labelled factors $x$, retain $(x_1x_2x_3,x_4)$. The [logarithmic action](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_MULTIPLICATION_MASS_SHELL/publication/v0.1/manuscript/SRG_MULTIPLICATION_MASS_SHELL_v0.1.tex#L475) adds $(s,t,u,-s-t-u)$ to the four logarithms. It induces reciprocal scaling by $\exp(s+t+u)$ and its inverse. `fibres` proves that for any two tuples with identical retained data, exactly one pair $(s,t)$ takes one tuple to the other with $u=-s-t$. Two unconstrained real parameters are lost. This conclusion uses the specified grouping.

## Adding dimensions

`correspondence` proves a bijection to the [conditional positive shell](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/SRG_REDISCOVERY/PAPERS/SRG_MULTIPLICATION_MASS_SHELL/publication/v0.1/manuscript/SRG_MULTIPLICATION_MASS_SHELL_v0.1.tex#L503) at fixed $K,c>0$, with $E=KR$, $p=KX/c$ and $m=K\sqrt q/c^2$. `boost` checks the transformed coordinates under reciprocal scaling. These formulas assign roles to the variables. The proof supplies neither a measured speed nor a physical identification of the kernel.
