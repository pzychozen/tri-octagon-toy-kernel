# Two Three-Way constructions

## The reciprocal transformation

[Klein](TriOctagon/Klein.lean) uses homogeneous pairs $(x,y)$ to represent the input $x/y$. This avoids treating division by zero as a value at an affine pole. Put $c=A+1$ and $\Delta=c^2-B^2$. For the [quadratic map](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/three_way_reconstruction/source/02_quotient_scaling.tex#L5), interchanging coordinates interchanges numerator and denominator. The transformation $(x,y)\mapsto(cx-By,Bx-cy)$ scales both output coordinates by $\Delta$. It squares to $\Delta$ times the identity and commutes projectively with the interchange.

Choose $d^2=\Delta\ne0$. In the new pair $((c+B)(x-y),d(x+y))$, the two generators act by sign and reciprocal, respectively. `normalized` proves the transformed numerator and denominator are the old pair times the same nonzero scalar $4(c+B)$. `klein_four` gives composition by two independent binary additions and `four_distinct` checks faithfulness on the input $(2,1)$. At $A=1$, the original pair has equal entries. The reduced rational function is constant wherever evaluated after cancellation.

## The six measurement triangles

[Patches](TriOctagon/Patches.lean) works on the same finite triangles as [the registered circles](PAIRED.md). Label zero is opposite panel one. Rotating by a third of a turn increments the index. The half-turn about the horizontal axis through the center negates the index, swaps the height and sends the lateral parameter to its negative. This preserves the lateral bound, so both image equalities hold on the entire triangles.

The [finite bridge](https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/three_way_reciprocal_hierarchy/source/06_bridge.tex#L23) pairs label $(j,\epsilon)$ with $(j,j+\epsilon)$ modulo three. Each ordered pair of distinct labels occurs exactly once. There is a unique group element sending any given label to any other. A pure height flip commutes with the rotation and cannot replace the half-turn in this action.

This correspondence requires a choice of orientation and starting label. The proof supplies no continuous parameter or new dynamics.
