# NGI 09 · What the write guard protects

**Every first write disagreement between the NGI 08 learned policy and the feasibility-plus-confirmation guard involved a substituted message.** Of 36 histories with different write sequences, the learner made 25 substitutions that passed the output checks and 11 that failed on the first divergent write. The guard held each time. None of the five additional exact writes was the first change in a history.

The [event list](changed-events.csv) pairs rows by history, round and requested primary. Filter name to decide and firstDifferentWrite to 1 to see these 36 cases. The policies can differ in prior requests for a reply and the associated elapsed time even before their writes diverge. This is an event comparison across evolving histories, without a claim that every later change follows solely from the first one.

## Audit of the NGI 08 fresh bank

[Ledger](ledger.csv) · [Write differences](deltas.csv) · [Outcome transitions](transitions.csv) · [Input digests](inputs.json) · [Audit code](audit.mjs)

Each row contains 8,192 opportunities on 1,024 histories, eight per history. Exact means a valid edit with the sent word. A substitution is a decoded word different from the sent word. Failed edits are disjoint from the two passing columns. A guard-only failure lost the 5° protection while retaining nominal signs.

| Policy | Exact | Substituted and passed | Lost guard only | Lost sign | Echoes | Utility |
|---|---:|---:|---:|---:|---:|---:|
| Trust usable | 2,239 | 422 | 17 | 95 | 0 | −6,185 |
| Confirm usable | 2,210 | 0 | 0 | 0 | 7,586 | 692.8 |
| Feasibility then confirm | 2,210 | 0 | 0 | 0 | 2,743 | 1,661.4 |
| Learned | 2,212 | 31 | 3 | 12 | 1,826 | 1,024.8 |
| Learned with margin and feasibility | 2,211 | 25 | 3 | 9 | 1,679 | 1,215.2 |
| Learned with margin alone | 2,211 | 25 | 3 | 9 | 4,741 | 602.8 |

I checked each score in fifths of a utility unit. Exact edits earned 5, passing substitutions lost 60 and failed edits lost 150. Every echo cost 1. Aggregation reproduces the five handoff ledger rows. The handoff's margin row corresponds to **screen**, the version with a feasibility precheck. The separate **learnedMargin** condition asked more often.

The learned policy made 51 additional writes and skipped three exact ones. The additions comprised five exact, 31 substituted passes and 15 failures. The policies shared 2,207 exact writes and 5,931 holds. Thus the learner's 33 additional passing edits represent only two net exact edits. Its 15 failed writes occurred in 13 histories. Twelve sign losses produced 21 damaged checkpoints across 11 histories because impairment could persist through later holds.

## Frozen guard schedule

The [replay](replay.mjs) runs the NGI 08 participant twice on the same NGI 06 fresh layouts, four supervised lessons, common rotations, requested selector sequence and protected response checks. It retains the local feasibility check, actual return path, permission and 4,096 free updates after every request. The clean arm removes only forward transmission faults. The controller and grader still run in separate processes. Both responses are evaluated with the original NGI 08 decision rule. The faulty [CSV](replay/fresh/askValid.csv) and [summary](replay/fresh/askValid.json) matched the earlier archive byte for byte. The [clean CSV](replay/fresh/cleanGuard.csv) and [summary](replay/fresh/cleanGuard.json) are new controls.

| Forward channel | Substitutions | Unreadable | Screened out | Reply denied | Valid writes | Preserved holds | Echoes | Communication updates |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Clean | 0 | 0 | 5,257 | 0 | 2,935 | 5,257 | 2,935 | 1,742,425 |
| NGI 08 mixture | 1,607 | 606 | 4,843 | 533 | 2,210 | 5,982 | 2,743 | 1,708,825 |

No substituted writes, lost signs or failed margins occurred in either arm. Substitution is counted before checking whether the payload is usable. It can overlap unreadability or geometric refusal. Echo and grant delivery were reliable. These results do not cover a corrupted acknowledgment or two cancelling timing errors. Removing faults increased writes by 725 overall. The clean arm wrote on 839 opportunities where the other held, and held on 114 where the other wrote. Their accepted histories can differ by then.

[The schedule](tape.json) stores two arrays, clean and faulty, indexed by 1024 × round + i. Both use the same i, round, j and sent values. Each packet conveys a protected interval and sign, not a route recommendation. The independent navigation task has no authority to change a recorded guard action.

- sent, heard, echo and ack are the forward word, decoded word, returned word and received grant. A missing observation is null. A decoded integer can still be an invalid payload.
- canPlan is 1 for a locally feasible candidate, 0 for a rejected candidate or null for unreadable input. Only feasible candidates request an echo. A wrong candidate can pass the screen. The separate possible field is the grader's sign-only feasibility test in that particular history.
- writes, valid, guard, kept and lost record the actual decision and graded outcome. A zero guard field on a hold means there was no write to score. No counterfactual safety check is claimed for withheld edits.
- ticks charges 150 forward updates and another 175 if asked. Enrollment, free holds, task costs and environmental checks are separate.

Schedule SHA-256 is b2795d3b8ecdf00662797123ba97bbd0a20b913e18ca8129725f96c088d84431.

## Repeat

Use Node 24.24.0 from Command Prompt in this folder. The sibling NGI 05 through NGI 08 folders and local toy checkout are required. Verification regenerates the two local replay runs and checks the frozen schedule and audit tables. Removing the check flags regenerates those local files.

~~~cmd
conda activate torment
node replay.mjs --check
node audit.mjs --check
~~~
