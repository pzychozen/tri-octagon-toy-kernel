# How many states remember the winding?

[Two families](README.md) · [Lower bound](../lean/modules/TurnBound.lean) · [Matching reader](../lean/modules/TurnReader.lean) · [The fixed-length proof](../lean/modules/FixedWords.lean)

Consider a deterministic machine with a fixed initial state and a fixed transition for each letter E or M. It receives one letter at a time, with no position counter, side label, orientation or other input. At closure it must answer using its final state alone. The cost of detecting crossings is outside this model. The bound concerns the **net** winding at closure, so intermediate excursions may be arbitrarily large.

## The exact minimum

The exchange bit alone requires four states on all closed words. For the magnitude, let $B$ be a nonnegative integer with $|w|\le B$. The minimum number of states is

$$
D(B)=
\begin{cases}
1 & B=0,\\
4 & B=1,\\
2B+3 & B\ge2,\quad 3\mid(2B+1),\\
2B+1 & B\ge2,\quad 3\nmid(2B+1).
\end{cases}
$$

Since the exchange bit is the magnitude modulo two, the same minimum suffices to answer **either question after the state has been saved**. If winding is unbounded, no finite machine can report every magnitude.

| Winding limit | States for magnitude or both answers | Reflection modulus |
|---:|---:|---:|
| 0 | 1 | Constant output |
| 1 | 4 | Use parity |
| 2 | 5 | 5 |
| 3 | 7 | 7 |
| 4 | 11 | 11 |
| 5 | 11 | 11 |
| 6 | 13 | 13 |
| 7 | 17 | 17 |

### Why a smaller machine fails

Let $T$ be the operation of reading ME and $R$ the operation of reading EM. From an initial state $s$ on an $N$-state machine, the first $N+1$ terms of the forward sequence must repeat. Say $T^i s=T^{i+p}s$, with $1\le p\le N$. This remains an equality if $p$ is replaced by any positive multiple of $p$.

Put $d=p/\gcd(p,6)$. Since $p\mid 6d$, the two prefixes of $i$ and $i+6d$ forward pairs end in the same state. Append the **same** $i+6B$ reverse pairs to both. In the sector-zero convention the resulting windings are $-B$ and $-B+d$. If $0<d<2B$ both satisfy the promise and have different magnitudes, which is impossible. Hence

$$
2B\le \frac{p}{\gcd(p,6)},\qquad p\le N.
$$

For $B=1$ the least such period is 4. For $B\ge2$ any nontrivial common divisor forces $p\ge4B$. A coprime period must be odd and avoid multiples of three. The first such candidate above $2B$ is $2B+1$ or $2B+3$, both smaller than $4B$ in the relevant cases. This proves necessity without assuming any particular form of transition.

### A machine attaining the bound

For $B\ge2$ take $p=D(B)$ and start at zero. Use the two reflections

$$
M:s\mapsto-s\pmod p,\qquad E:s\mapsto1-s\pmod p.
$$

Each reflection squares to the identity. Consequently a cancellation leaves the state unchanged. An ME pair adds one and an EM pair subtracts one. A closed journey reduces to $6|w|$ equal pairs, giving $s=6w\bmod p$ up to the starting orientation. The residues of $6n$ for $-B\le n\le B$ are distinct, because $6$ is invertible modulo $p$ and $p>2B$. Store the absolute value for each residue in a lookup table.

For $B=2$ this gives the supplied five-state machine. For $B=3$ the same two rules modulo **seven** distinguish the neighboring 3B schedules. For either modulus 5 or 7 the answer is $\min(s,p-s)$ on its promised domain. For other moduli use the lookup above.

For parity, keep two bits initially zero. On M toggle the first. On E toggle the second exactly when the first is set. Read the second bit at closure. The [supplied parity proof](../lean/modules/TwoFamilies.lean) applies at arbitrary winding. When $B=1$, parity is the magnitude, giving the matching upper bound there and a lower bound for unrestricted parity.

## Even a fixed length of 24 requires five states

Could four states report the magnitude if the detector always delivered exactly 24 crossings with four of each individual line? The variable-length argument above does not settle this case. The answer remains **five** under the letter-input model.

Use only four-block words in $F=(ME)^3$ and $H=(EM)^3$. Every block visits each of the six lines once, and the correct magnitude is the absolute difference between the number of F blocks and two. Denote the state transitions induced by these blocks by the same letters.

After three blocks, the pair of answers obtained by appending H or F takes four distinct values. With at most four states these signatures identify every state.

| State | Representative prefix | Append H | Append F |
|---|---|---:|---:|
| A | HHH | 2 | 1 |
| B | HHF | 1 | 0 |
| C | HFF | 0 | 1 |
| D | FFF | 1 | 2 |

Write $a,b,c$ for the states after HH, HF, FF. Appending H and F sends these to $(A,B),(B,C),(C,D)$ respectively. The output of $A$ itself must therefore equal the first entry of the signature of $a$. The output of $B$ must equal both the second entry for $a$ and the first for $b$, and similarly for $C$. The possible triples reduce to ABC, BCD, CDA and DAB. In each case the signatures force the following behavior.

| $abc$ | Four-cycle | Other map |
|---|---|---|
| ABC | F | H fixes A |
| BCD | H | F fixes B |
| CDA | F | H squared fixes A |
| DAB | H | F squared fixes B |

This cannot happen. The individual letters obey $M\circ F=H\circ M$ and $E\circ H=F\circ E$. A point fixed by the square of one block therefore yields a point fixed by the square of the other. A four-cycle has no such point. [FixedWords.five](../lean/modules/FixedWords.lean) checks the argument using just twelve of the sixteen block words. The five-state upper bound applies because 24 crossings cannot produce more than two turns.

If a machine instead receives each entire block as one input, it can count the number of F blocks modulo four. Counts 0 and 4 require the same answer. That different input convention explains why the letter-level assumption matters.
