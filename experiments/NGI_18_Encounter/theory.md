# NGI 18 · What can a meeting change?

This argument uses the [047 Exchange observer](../../notebook/TriOcta_Lab/web/return-flow.js) on a frozen trajectory, with one fixed flight time $d\ge1$, fixed winding step $k$, and at most one launch each tick. We allow the current [recognition result](../../notebook/TriOcta_Lab/web/return-identity.js) to condition a new pole decision. Native dynamics, Z, contact windows and transmitted signatures stay fixed.

## Release, contact and trigger

Write $L_t=1$ when Z is valid, its end $s_t$ is open, and its nearest letter $j_t$ is within tolerance. Exchange launches on **every** such tick, including ticks without arrivals. Define $B_u(s,j)$ to require a valid Z at end $s$, an open gate there and bearing within tolerance of $90°+120°j$. A launched packet takes the post-decision sign $p=\pm1$ of its source pole. At $u=t+d$ its contact and meeting indicators are

$$
b_t(p)=j_t+kp\pmod 3,\qquad
C_u(p)=L_t B_u(-s_t,b_t(p)),\qquad
M_u(p)=C_u(p)L_u [j_u=b_t(p)].
$$

A reachable arrival implies release since the nearest letter is at least as close. A different-letter arrival can be read but cannot trigger a flip. A same-letter meeting may still hold its pole. In 047's separate Z-selection mode an eligible arrival suppresses release, so meetings are impossible. The fixed-release proof below is for Exchange only.

## What survives and what can be identified

Let $a_v$ be the decision to flip at a meeting and let $I_s(v)$ select the meeting end for a local rule or both ends for a coupled rule. The post-decision pole is

$$
P_s(t)=P_s(-1)(-1)^{\sum_{v=0}^{t} I_s(v)M_v a_v}.
$$

Each executed flip multiplies the sign by $-1$, proving the formula by induction. Two policies with equal initial signs differ at a pole exactly when their executed flip counts there have opposite parity. For $k\not\equiv0\pmod3$, the two letters $j_t\pm k$ differ. A known release letter and target then reveal the sampled pole, hence cumulative parity given initialization. One sample cannot reconstruct the sequence of flips. For $3\mid k$ the endpoint is blind to the sign. Coupled flips preserve the product of the two signs.

**A known reference is essential for reading the event.** During silence, with the flight queue cleared and no meetings, the sign remains exactly constant for 4,096 updates or any duration. A forced release through a known letter can read the surviving sign even when natural Z never releases. If the initial sign $P$ is fair and independent of the executed parity bit $F$, then $\Pr(P(-1)^F=+1\mid F=f)=1/2$ for either $f$. A single post-hold sign or its route then carries zero information about that bit. Independence is required here, for instance in the [controlled one-meeting probe](trace/check.mjs) with arrival fixed externally. An endogenous multistep encounter history can depend on the hidden sign. A second known reference or an observed pre-event route changes the information available.

The 047 unconditional local rule writes **meeting parity** regardless of whether a payload was accepted, rejected or unreadable. A rule flipping only on recognized meetings writes accepted-meeting parity instead. Neither parity gives the count or the inferred source. Even a rejected arrival can trigger the unconditional rule. The held sign is an explicit observer register. No native variable learns from the meeting.

For the fixed replay, the routing state needed to continue is the two signs and the last $d$ sampled departure signs, with dark ticks given by the calendar. The queue matters even if current poles agree. A queued bit can be dropped if both choices give the same future **contact and meeting** indicators. They then also give the same reader outcome. This justifies merging equivalent histories in the [hindsight bound](ceiling/ceiling.mjs) for rules with no further memory. A learned policy may carry extra state.

A meeting at $u$ sends a **fresh** normalized, labelled triad. Its next target is the original letter exactly when $k(p+P_{s_u}(u))=0\bmod3$. For nonzero step modulo three the two sampled signs must be opposite. A local flip achieves this only if the receiving pole previously agreed with the old departure sign. The return still needs access at $u+d$. Returning to a letter does not establish payload recovery. The relative reader compares $|\langle x,y\rangle|^2$, so common phase changes of $y$ and identical copies are invisible. Source identity cannot be inferred universally. The optional graph half-turn uses flight-time parity, independent of flip parity.

## Delayed credit

Let $A_u$ indicate a valid signature match between the packet emitted at $t$ and the receiver at $u$. It is fixed for that pair of ticks irrespective of target. A blocked packet has no online verdict. Its hypothetical match is used only in offline analysis. Actual acceptance is $Y_u=C_u A_u$. For two decisions at the same meeting at $t$, with identical preceding history and pre-flip sign $p$,

$$
Y_{t+d}^{\rm flip}-Y_{t+d}^{\rm hold}
=A_{t+d}\big(C_{t+d}(-p)-C_{t+d}(p)\big).
$$

No earlier arrival can change because all earlier flights are already committed. The triggering verdict at $t$ is evidence available **before** the action. Credit the outgoing packet to its departure at $t$ even if more flips occur in transit. An immediate acceptance difference requires an in-horizon match and exactly one accessible destination at the opposite end. If the two reachabilities coincide, future meetings can still diverge through different letters or a persistent pole difference. To measure the full effect replay both continuations. An episode ending before $t+d$ leaves that flight censored.

The [online learner](observer.mjs) tags only a meeting departure with its source side, conditioning bit and chosen direction. The previous flight due on that tick is graded first. A blocked tagged flight contributes a zero to its own assignment, and an untagged nonmeeting release still counts in system yield. Where training stops, pending tags whose outcomes arrive too late are excluded from training. This estimates the sampled immediate reward. Persistent sign changes, different opportunities to meet, and action selection can change the distribution of future samples. The update alone does not identify a long-run causal effect. In mixed replays the learner observes matches, including false matches. Only the evaluator knows how many came from the receiver's own trajectory.

Across policies, the accepted-count difference equals accepted gains minus accepted losses on changed contacts. Report due flights $D$, contacts $C$, accepted $Y$, rejected $R$ and unreadable $U$ separately. Yield $Y/D$, availability $C/D$ and conditional acceptance $Y/(Y+R)$ answer different questions, with $C=Y+R+U$. Empty denominators are undefined. More contact can lower the accepted count. At 30° start and delay 15, seed 24 with $k=-1$ went from 1,160 contacts and 231 matches under fixed poles to 1,576 contacts and 215 matches under unconditional local flips.

## A zero-gain calendar

The [047 seed 24 test](../../notebook/TriOcta_Lab/tests/return-delays.mjs) checks that every live upper tick is $0\bmod4$ and every live lower tick is $3\bmod4$ at **start 0°**, with the two observers still **offset by 30°**. These are necessary conditions on that recording. Upper-to-lower flights require $d=3\bmod4$ and lower-to-upper flights require $d=1\bmod4$. A single fixed delay permits at most one direction. Every possible meeting is consequently at an end whose outgoing flights can never reach the opposite end.

Thus **every meeting-only local policy** leaves all contacts and verdicts identical to fixed poles for this calendar, regardless of classifier, learning history or foresight. At delay 15 the [archived comparison](../../notebook/047_Torus_Return/delays.csv) shows 71 local flips and 74 redirected flights with zero gained or lost contacts. The opportunity to learn a routing advantage is absent. Coupling the poles, changing the calendar or allowing different delays removes a premise of the proof. None alone guarantees a benefit.
