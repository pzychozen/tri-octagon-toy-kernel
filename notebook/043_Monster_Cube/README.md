# 043 · The cube was already in the dual tetrahedra

[043 × 044 · Inner arcs and the outer panels](inner_gate/README.md) · [Clock controls](../TriOcta_Lab/HARMONICS.md) · [Crossing data](inner_gate/results.json). The later work checks the inner arcs on the finite outer panels, including the onset of three simultaneous crossings.

**Later implementation** · [Four instruments in TriOcta Lab](../TriOcta_Lab/CUBE.md) · [Supplied addendum](originals/Research_043_Cube_Contact.pdf) · [Finite octagon checks](../TriOcta_Lab/VALIDATION.md#cube-geometry). The original placement review follows below.

[Interactive placement study](placement.html) · [Axial view](tet.png) · [24 flags](arc.png) · [Checks](checks.txt) · [Previous study](../042_Portal_Geometry/channel_swap/README.md) · [Notebook](../START_HERE.md)

**The two tetrahedra in the lab already supply every corner of Paper I's cube, in a recoverable order.** The papers fix the cube, its spherical circles and its labels. The choice of where to put them inside the folded Tri-Octagon remains with the designer. This review proposes a placement for the full cube and Hilmir's smaller copy. No changes to TriOcta Lab, the native kernel or the accepted reference.

![Two cubes in the actual centered shell mesh](nested.png)

## Start with the existing vertices

[Paper I](originals/Monster_Paper_I_v0.1-1.pdf), §§1–3, numbers the three coordinate bits from the least significant. Normalize each point returned by the [existing mapper](../TriOcta_Lab/v40/dual_tetra_mapper.py) to unit length. Its positive and negative signs then agree exactly with

$$
p_v=\frac{((-1)^{v_0},(-1)^{v_1},(-1)^{v_2})}{\sqrt3},
\qquad v=v_0+2v_1+4v_2.
$$

| Existing mapper order | Paper I labels | Mask | Parity |
|---|---|---:|---|
| A₀, A₁, A₂, A₃ | 0, 6, 5, 3 | 105 | even |
| B₀, B₁, B₂, B₃ | 7, 1, 2, 4 | 150 | odd |

Central inversion sends $v$ to $7-v$. Look along 0–7 to recover the two opposed triangular projections. The 12 straight cube edges join vertices differing by one bit. The 12 tetrahedral edges join vertices differing by two bits. The two vertex sets therefore support two different choices of edges. The earlier hinged 45° construction remains a separate historical object.

There is a second exact match. In the unmarked construction, **both** tetrahedron masks occur in the intersection of the two signed path spans. In full it is $\{0,105,150,255\}$. Neither tetrahedron is in the star span. Repeating either mask across three channels gives a weight-12 word in each of the two final registrations. Parity of the tetrahedron alone cannot select a handed branch.

## A proposed placement with no arbitrary twist left over

Paper I §1 and archive CP02 distinguish the spherical attachment from the folded shell. The historical 24 directions are $120j+45k$ degrees modulo 360. Gray ordering $v=k\mathbin{\mathrm{XOR}}(k \gg 1)$ matches labels to slots. It does not equate the distances on the sphere and the fold. The laboratory mesh has 18 welded vertices. Treating its three octagons as 24 distinct physical corners would lose those welds.

My choice is to use the [centered shell](../TriOcta_Lab/lab.py) and the **ordered** outward normals $n_0,n_1,n_2$ from [Paper C geometry](../TriOcta_Lab/kernel_physics/geometry.py). Let $z$ be the unit vector up its threefold axis. For cube-coordinate basis vectors $e_j$ define

$$
R e_j=\sqrt{2/3}\,n_j+z/\sqrt3.
$$

The normals are 120° apart and sum to zero. Taking dot products gives orthonormal columns, and the actual panel order gives determinant +1. Thus $Rp_0=z$, $Rp_7=-z$. At corner 0 the three tangent directions from CP02 are $(e_j-p_0/\sqrt3)/\sqrt{2/3}$. Under this rotation they become exactly the three panel normals. This fixes the twist once the diagonal, its direction and the panel labels have been chosen.

The lab’s [existing dual view](../TriOcta_Lab/web/observers.js) uses a display basis with determinant −1. It is fine for that view. Copying it as a proper spatial rotation would reverse the directed-arc convention. The preview builds the arcs in Paper I coordinates first and applies the positive-determinant rotation to all points.

### How large should each cube be?

Use width one as in the lab. The center-to-panel distance is $d=\sqrt3/6$. Let $s$ be the inner scale, initially 0.84, and $r$ the circumradius of the larger cube. Use points $rRp_v$ and $srRp_v$. The largest projection onto each panel normal is $2\sqrt2\,r/3$, attained at vertices 6, 5 and 3 respectively. The inner plane clearance is therefore $sd-2\sqrt2\,r/3$.

| Option at s = 0.84 | Outer radius | Inner radius | Outer cube versus inner panels |
|---|---:|---:|---|
| Fit inside both shells | 0.24249 | 0.20369 | 0.01387 clearance |
| Match each sphere to its shell | 0.28868 | 0.24249 | 0.02968 past the planes |
| Match each cube to its shell | 0.30619 | 0.25720 | 0.04619 past the planes |

**Default proposal.** Use $r=sd$ when both pairs are visible. The outer circumsphere touches the inner panel centers. Both wire cubes and their spherical arcs fit within the inner panel half-spaces. Changing the inner scale also changes the larger cube's radius in this mode. The other two options keep the larger cube fixed. In the [one sphere per shell view](paired.png), cross-layer overlap is intentional. The third option uses $r=\sqrt6/8$ and brings the three cube vertices to their respective panels. It lets the circumspheres extend farther.

These comparisons use the folded panels as boundaries. The shell is open above and below. A shared center and two display sizes imply no new coupling rule, independent states or communication between scales.

## From circles to 24 directed flags

Six spherical caps satisfy $f\cdot x\ge1/\sqrt3$ on the unit sphere, one for each signed axis. Three boundaries meet at each cube vertex. The 12 two-cap lenses each carry two arcs. In the [viewer](placement.html) choose **24 oriented arcs** and press **Follow partner**. Flag 0 runs from 0 to 2 and its partner 18 returns from 2 to 0 on another circle. Arc endpoints are exact in the model. Rendering samples each arc in 40 segments.

Each label $8j+v$ specifies one face incident to one vertex. The three labels starting at any given vertex make a triangle in the graph. This gives 24 same-start links, plus 12 reverse-arc links. I reconstructed all 36 from the outward orientation test and matched the complete retained CP06 adjacency. [All labels, partners, Gray slots and angles](flags.csv)

### A controlled comparison with Research 042

Exchange whole channels 0 and 2 while leaving vertex labels fixed. In the model of Paper I, this just permutes the three blocks in $G(C_\star,D_h)$. I checked every word in each hand. For the oriented graph, the same exchange generally changes which labels share an edge.

| Action on labels | Same-start edges retained | Reverse-arc edges retained | Image of positive code |
|---|---:|---:|---|
| Swap channel blocks 0 and 2 alone | 24/24 | 0/12 | Positive |
| Proper cyclic rotation of both axes and vertex bits | 24/24 | 12/12 | Positive |
| Exchange axes and bits 0 and 2, keep the same outgoing convention | 24/24 | 0/12 | Negative |

For instance, the reverse pair (0,18) becomes (16,2) in the first row. Flag 16 actually pairs with 9. The test compares labelled edges against the original list. The relabelled graph is isomorphic and no physical link has been destroyed. A mirror reverses the outward traversal convention.

This distinction is useful after [the Portal swap](../042_Portal_Geometry/channel_swap/README.md). There, J at the cut missed a difference that appeared after the update. Here, code membership misses a difference visible to the directed adjacency. These are two examples of information depending on the measurement. Neither calculation derives the other.

## What the four papers contribute

1. **[Paper I](originals/Monster_Paper_I_v0.1-1.pdf), §§1–7.** The marked construction has four diagonal choices and two signs. The later star/path construction uses all stars and all shortest paths of one sign. I regenerated the two 4,096-word codes, each with counts 1, 759, 2,576, 759, 1 at weights 0, 8, 12, 16, 24. The binary attachment of the triad matrix and the completion constraints are explicit additional choices. An octagon's visible angle supplies no automatic binary state or loop sign.
2. **[Paper II](originals/Monster_Paper_II_v0.1-2.pdf), §§1–3, 5–7.** This independent branch matches adjacent cells on a rectangular lattice. The labelled normal boundary recovers handedness under its stated conditions. Reconnection swaps three pairs of labels selected by a body diagonal. Each of the four choices raises the number of port-pair octads from 3 to 15. The reconnected boundary can hide changes of the diagonal field. Drawing a smaller concentric cube does not instantiate this side-by-side network.
3. **[Paper III](originals/Monster_Paper_III_v0.1-1.pdf), §§2–5.** The 36 graph edges supply generators. Two algebra colours per edge generate the 852-dimensional sector. With the stated uniform spin seed and classical product, the generating set reaches the 196,884-dimensional algebra. Channel cycling, proper spatial rotation and triality have different actions. An arc display can show the local generators without claiming to realize the full multiplication.
4. **[Paper IV](originals/Monster_Paper_IV_v0.1-1.pdf), §§1–8.** Three octad blocks organize the local algebra. The 35 retained actions restrict to 1,488 local idempotents. Fifteen commuting binary phase generators account for a kernel unseen in that restriction. The full stabilizer identification uses the paper's inherited lattice and VOA premises. The binary phases are distinct from the oscillator angles in the clock. The paper leaves an autonomous frame-breaking rule open.

### A small independent Paper II check

I used eight adjacent cells in a $2\times2\times2$ box, built the parity constraints and shared-slot equalities, then imposed zero on all 96 exterior bits. I measured dimensions over the binary field for all $2^8=256$ handedness fields, once with normal matching and once with diagonal 0–7 fixed for every reconnected cell.

| Matching | Global dimension | Hidden dimension at zero exterior | Boundary dimension |
|---|---:|---:|---:|
| Normal | 49 | 1 | 48 |
| Reconnected | 53 | 5 | 48 |

Thus a fixed attainable boundary has 2 completions under the first rule and 32 under the second, for its own model. Equal boundary dimensions do not imply identical boundary codes. These are static completions. A memory lifetime would require an evolution law.

## Suggested observations for the clock

* **Nested cube and tetrahedra.** Keep the existing scale control. Offer the three fits, the balanced view and parity labels.
* **Sphere and flags.** Follow each arc, its reverse partner and its two same-start neighbours. Keep the Gray label visible.
* **Channel comparison.** Compare a block swap, spatial turn and mirror with separate counters for preserved words and preserved labelled links.
* **Boundary experiment.** Use a separate adjacent-cell view for the 2 × 2 × 2 test. Compare hidden freedom at the same boundary dimension.

The open design choice is the intended physical contact between the two cubic layers and the folded panels. The preview leaves all three placements available.

## Evidence and reproduction

[Candidate 02 archive](originals/MONSTER_PUBLIC_REPRODUCIBILITY_v0.1_CANDIDATE_02_2026-12-04(1).zip) · [Independent checks](review.py) · [Results and hashes](checks.txt) · [Geometry](geometry.json) · [Viewer source](placement.template)

The four supplied PDFs match the archived editions byte for byte. All 160 manifest entries matched. The script reads archived data and the lab's geometry definitions. It does not run the archive's programs. I checked the selected finite constructions above. I did not rerun all 17 checkpoints or independently verify the full Griess or VOA results. Numerical geometry checks use absolute tolerance $2\times10^{-14}$, zero relative tolerance, and no random seed. Discrete tests use exact integers.

From this directory in Command Prompt, run

~~~bat
conda activate torment
python -B review.py > checks.txt
~~~

The self-contained preview works offline. I checked the three placement choices, axial view, arc endpoints and partner involution, plus a 390-pixel layout in Firefox.
