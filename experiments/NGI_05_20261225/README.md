# NGI 05 · What one clock can keep

**Keep the 5° rule as a standalone experiment when the old signs take priority.** It protects previously accepted decisions, can decline new ones, and requires one extra scalar. For arbitrary independent or rewritable associations, explicit storage performed better.

## What decided the archived calibration

The [independent replay](replay/README.md) reproduced 96 choices, including ties. The main search changed the shape on rounds 1, 6, 7 and 11, reaching 89.819° internally from 120° inputs. Across all 2,688 candidate evaluations, the first presentations of the two cues together always cost 512 misses. **Revisiting the first cue supplied all the information that ranked the shapes.** It tested how much the second lesson had disturbed the first one.

On the original two-cue editing task, the selected, fixed shape passed 2,046 of 2,048 matched branches. Both failures were already predictable at the edit. A small cross term reversed a very weak response before the subsequent 4,096 free updates. [Inspect the two misses](replay/misses.csv).

## What one running clock learned

The [continuous experiment](continuous/README.md) asks a harder question. Can the same clock take a second pair of lessons at an unknown common rotation while keeping the first pair? Each episode uses one receiver, four signed presentations and two holds of 4,096 free updates. Queries use both signs at unseen magnitudes. The two face accumulators stay disabled.

The added rule uses the current signed panel response and one correctness bit. Each lesson allows a semicircle of relative phases. The first face turns to the midpoint of the intersection with the previously allowed interval. **The face relationship holds the midpoint. One extra scalar holds the half-width for future edits.** A conflicting lesson is refused. Queries read only the faces and the signal and leave the state unchanged. The input map stays at aspect one. The free dynamics alone do not implement this update.

| On 64 preparations × all 16 assignments | Both old signs retained | All four signs correct at the end |
|---|---:|---:|
| Frozen calibrated shape | 393 | 393 |
| Interval, true feedback | 1,024 | 512 |
| Interval, 5° margin | 1,024 | 456 |
| Interval, reassigned feedback | 241 | 63 |
| Interval, every lesson flagged wrong | 256 | 64 |
| Two addressed slots, reused | 256 | 256 |
| Four addressed slots | 1,024 | 1,024 |

**Why half?** Each distinct cue line has two zero crossings around the circle. Four lines split the possible phases into eight open regions. Each has a different sign pattern. Only eight of sixteen assignments fit this single planar sign reader. The unguarded rule reached all eight on each preparation. It increased correct new pairs from 256 to 512 without losing a previously correct pair. Reversing lesson order in the independent calculation reverses which pair gets protected.

Old signs survived, but their analog gains moved. The guard raised the weakest observed old absolute gain from 0.000138 to 0.093742. With 3° Gaussian query noise the old error count fell from 36 to 0 and the new count rose from 1,184 to 1,322, each out of 4,096. Refused lessons count in the new errors. These are paired numerical trials with clean training. They establish neither universal noise immunity nor spontaneous learning.

[Equations and first correction](continuous/METHODS.md) · [Results across all twelve controls and variants](continuous/results/summary.csv) · [Noise](continuous/results/noise.csv) · [Independent cell check](continuous/check.mjs) · [Replay audit](replay/audit.json)

This local study uses the handoff 05 priority and the existing 042 reader. All new rules and outputs live here, outside the application, native dynamics, accepted reference, training, identity and Lean projects.
