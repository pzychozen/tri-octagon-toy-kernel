# NGI 17 · Which openings can the receiver actually hear?

**A 30° shift can spread contact around the turn.** The distinction is what turns relative to what. In the fixed-vertex experiment a mirror alone repeats the same opportunities. Turning over the wiring and shifting the upper inner motion gives six separated runs with twelve boundaries. The artificial twelve-way schedule reaches far more messages, at a very different switching cost.

[Summary and angular sweeps](summary.json) · [Spacing](spacing.json) · [Paired histories](histories.csv) · [Original pilot](mirror.mjs) · [New experiment](trial.mjs)

## How much of the original task is a listening problem?

I extracted the supplied NGI Mirror pilot and checked its reference counts against the published NGI 14 archives. All 192 different-lesson original histories matched. Direct integration with an independent pair per policy and the shared-oscillator shortcut gave byte-identical [output](original.txt). [Fresh seeds](fresh.txt), [tenfold noise](noisy.txt) and [five-tick shift](shifted.txt) reproduced the reported effects. This pilot supplies a context cue.

Of 230,400 messages, 47,896 touched the spring. The listener read 47,166 correctly (98.48%). Among 182,504 untouched packets it guessed 91,286 correctly (50.02%). There were 91,218 misses without contact among 91,948 errors. With independent fair signs and a decision at packet end, an untouched packet cannot beat guessing in expectation. If p is coverage and q is accuracy given a touch, average accuracy is (1−p)/2 + pq. A single early touch may provide very little signal.

## What does a 30° offset mean?

[Geometry](geometry.mjs) uses all 37 sites at scale coefficient 0.885. For endpoints P and Q, every other site X must satisfy (P−X)·(Q−X) > 10⁻¹¹. A route is open when that condition holds. Lower wires join O3, O10 and O0 to I1, respectively. Upper waist reflection uses O4, O11 and O7 to I6. Turning the wiring over about y uses O11, O4 and O7 to I16. Local vertex indices are zero-based. The latter selects the lower mask at the opposite relative angle.

The queries here are the NGI 14 fixed vertex pairs. The Research 043/044 arc contacts use a different test. Each NGI 14 half has three listening intervals with six start/end boundaries. At 3,600 uniformly spaced angular midpoints we found the following.

| Pose | Open fraction of the full turn | Separate runs | Boundaries |
|---|---:|---:|---:|
| Lower | 41.92% | 3 | 6 |
| Both halves, waist reflection | 41.92% | 3 | 6 |
| Both halves, reflected and shifted 30° | 66.92% | 3 wider | 6 |
| Both halves, turned over and shifted 30° | 83.83% | 6 | 12 |

* Rotating both upper sets of endpoints together by 30° preserves their relative registration. Rechecking all blockers at the 2,520 clock samples found exactly the original masks for these wires.
* Turning the upper inner vertices alone by 30° while keeping the original common breathing scale changes availability. The separate upper motion used for the main shift instead takes its scale and angle from θ+30°, keeping the lower motion at θ. The 37-point calculations test blockers on the split set. These split poses deform the folded octagons. They need an added geometric degree of freedom. Only the unshifted wire choices are taken directly from the rigid family.
* A positive 30° offset in angle differs from substituting tick i+30 on 79–86 of the 360 ticks of each nonuniform profile. Uniform rotation gives zero differences. The synthetic stagger control uses tick 31i mod 360, a permutation of one lower calendar. It changes the offered route 152 times on the original cued profiles.
* The archived numerical endpoint search gives first center c ≈ 75.87851° and width 50.26681°. In the turned-over construction the two center families are c and −c−δ modulo 120°. A shift δ = 180°−2c ≈ **28.24298°** interleaves the centers at exactly 60° within this interval model. With δ = 30° the spacings alternate between 58.243° and 61.757°. Equal angular gaps need not mean equal times or optimal message accuracy. [Spacing check](spacing.mjs)

## A hidden change, without a context cue

We retained the NGI 15–16 bank, seven occupied triads per receiver and original Research 042 Z-mode spring, listener, noise 10⁻⁹, masks and timing. Each of 192 paired histories draws 40 turns of 30 twelve-tick packets. The world repeats with probability 0.9 before switching to alternation on an undisclosed turn from 17 through 25. The two possible request distributions are permutations of 50/45/5 percent. Each selector commits before that turn's draw. Every baseline score matches the NGI 15 and 16 history files. Only one requested route can touch the spring at a tick. A mask can offer several routes in sequence within one packet. Each route's first eligible sample in that packet contributes one opportunity to the locally measured demand fraction. The selector sees measured hits, its own calendar and retained state. True requests, signs and hidden labels are confined to the generator and grader.

| NGI 16 arm | Packet coverage | Correct signs | Actual active ticks | Route changes per turn |
|---|---:|---:|---:|---:|
| Original | 19.53% | 59.27% | 16.82% | 6 |
| Turned over, lower wins ties¹ | 31.01% | 64.64% | 26.09% | 8 |
| Upper inner +30°, shared scale | 30.54% | 64.50% | 27.73% | 6 |
| Reflected +30°, separate scale | 29.10% | 63.96% | 26.75% | 6 |
| Turned over +30°, separate scale | 36.37% | **67.36%** | 31.16% | 12 |
| Trimmed turned +30° | 22.64% | 60.33% | 16.94% | 12 |
| Synthetic stagger | 96.26% | 87.58% | 17.28% | >150 |
| Disconnected | 0 | 49.83% | 0 | 0 |

¹ The lower side wins whenever it has any offer. The upper can fill idle slots. A turn's change count includes transitions to and from idle, cyclically within the planned calendar. It excludes internal changes that preserve a route and resets between turns.

The new motion alters what can be observed. The untrimmed turned +30° selector made 115 wrong votes among 7,598 definite observations, compared with 433 of 6,957 on the original. Over 7,680 turns it chose the correct lesson 4,519 times versus 3,127. Wrong choices were 658 versus 808. It also switched directly between lessons on 148 unchanged-world turns versus 118 originally. The previous tendency controller, NGI 15, reached 67.56% with the untrimmed option and 60.34% trimmed. There is no uniform advantage to doubt here.

### Match the cost

The trimmed control retains central stretches of each of the two available runs for each route, splitting that route's original quota approximately in half. Every motion has exactly the original scheduled count per route and at most 12 cyclic changes. The trimming rule is an added timing constraint. As the learned policy chooses different motions, total scheduled and actual contacts can still differ across histories.

A second test caps **realized spring contacts at 1,500 ticks per history**. The receiver decrements this budget after each local one-step force residual, then stays disconnected once depleted. No current or future request enters that decision. All six arms exhausted the cap without a single contact-mask discrepancy in this noise regime. Every arm used 288,000 active ticks over 230,400 packets. Planned changes remained at most 12 per turn. Shutting down the arm can add one final edge. Higher-access arms can consume their quota sooner. This matches aggregate access, without controlling its placement relative to the hidden switch.

| Equal realized access | Accuracy | Gain over original, paired 95% interval in points |
|---|---:|---:|
| Original | 55.698% | reference |
| Turned over | 55.747% | +0.049 [−0.023, +0.120] |
| Reflected +30° | 55.341% | −0.357 [−0.426, −0.289] |
| Turned over +30° | 55.702% | +0.004 [−0.069, +0.078] |
| Trimmed turned +30° | **56.329%** | **+0.631 [+0.554, +0.708]** |
| Signed center, turned over | 55.668% | −0.030 [−0.101, +0.042] |

Most of the raw 30° gain disappears when contacts cost the same. Spreading the limited access among more packets helped in this test. The intervals use mean paired differences ±1.96 standard errors across 192 histories, conditional on the bank, without multiple-testing adjustment.

## Can the waist choose?

Each half supplies the largest positive open-route clearance at that tick, zero if closed. For upper u and lower d, set η = (u−d)/(8(u+d)) when either is open. This is a proposed coupling from geometry. Evaluate the Torus focus field before balancing, with upper and lower weights 1+η and 1−η. The axial force at the center is −4Hη/(R²+H²+a²)². Choose the upper side for negative force and lower otherwise. A closed chosen side is silent. Neither open means no offer.

This control exactly equals choosing the greater gap. The checks compare every tick with a direct difference. On the shifted waist mirror this yields the same routes as simply filling idle slots. On the unshifted turnover, signed selection gave 64.14%, reversing the selector 54.49%, lower alone 59.27%, upper alone 57.98%, and ordinary lower-first filling 64.64%. The signed signal has a usable direction. Its physical origin and a unique advantage over direct comparison remain unestablished.

All 4,608 arm-history combinations retained their learned labels and active selector through another 4,096 free ticks, passed strict protected-memory undo and maintained the checked older angle gaps. They include the same baseline histories under many controls. They are not independent preparations. No energy carrier, kernel feedback, self-recognition or physical magnetic field is assumed.

## Reproduce

From this folder use Node 24. The original appendix is preserved as a standalone script. The four cued runs, a direct replay and the uncued trials are separate. Run without MIRROR_CHECK to regenerate histories. The full trial uses up to six workers.

~~~cmd
conda activate torment
set REPO=../..
node mirror.mjs "%REPO%" > original.txt
node mirror.mjs "%REPO%" 982451 > fresh.txt
node mirror.mjs "%REPO%" 982451 1e-8 > noisy.txt
node mirror.mjs "%REPO%" 982451 1e-9 5 > shifted.txt
node mirror.mjs "%REPO%" 0 1e-9 0 --direct > direct.txt
fc /b original.txt direct.txt
set MIRROR_CHECK=1
node trial.mjs
node spacing.mjs --check
node summary.mjs --check
~~~

In [summary.json](summary.json), pilot is cued. Uncued and capped use NGI 16. Trit uses NGI 15. Coverage and conditional scores use percentages, with null for undefined rates. Angle and turned are relative-angle sweeps in one-degree increments, integrated at 0.1° midpoints. They compare whole reference poses and do not certify every intermediate deformed mesh. The seven actual 30° schedules were additionally checked on the split 37-site mesh.
