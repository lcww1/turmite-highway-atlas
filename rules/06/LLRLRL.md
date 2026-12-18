# LLRLRL

![The blank highway travelling north-west over twelve periods and one enlarged period](../../images/LLRLRL.png)

| From the blank start | Completed moves |
|---|---:|
| First periodic position up to translation | 1,076,356,698 |
| First periodic position and incoming heading | 1,076,356,699 |
| First periodic position, heading and exact read | 1,076,356,750 |
| Least period | 220 |

Every 220 moves the head travels two cells west and two north. At colour onset the head is at (−709, 599) facing north and reads 2. The path begins to repeat 52 moves before the colour trace does.

**Prior report.** Tim McNamara [certified the blank-start trace](https://github.com/timClicks/turmite-autoresearch/blob/9f933d66bcbdf405a81095a7c95a655773cf95b4/experiments/archive/2026-12-05-llrlrl-highway/README.md) in December 2026. The Atlas previously indexed his proof in the coverage table. The independent replay agrees on all 220 reads. [Earlier output](../../data/coverage/evidence/llrlrl-blank-start.txt) · [Atlas period CSV](../../data/traces/LLRLRL.csv)

**The journal observation.** Gajardo, Lutfalla and Rao, [*Ants on the highway*](https://doi.org/10.1007/s11047-025-10018-9), *Natural Computing* 24 (2025), 497–509, §3 p. 503, report no highway on the zero grid even after ten billion moves. Applying their Definition 1 gives a permanent highway before that horizon. At exactly ten billion moves, direct simulation and translation of the certified period both put the head at (−81,124,738, 81,124,630), facing north and reading 3. The source of the disagreement is unknown.

**Theorem 3.** The authors construct an infinite family from prepared starts. Our check reproduces their period formula 220 + 24n. Its Figure 14 zero-link example and the blank highway have the same period and the same six symbol counts. Their cyclic read words differ. The six consecutive reads `054540` occur in the blank cycle and nowhere in the prepared cycle, even across its end.

[Compare the two paths interactively](https://lcww1.github.io/turmite-highway-atlas/llrlrl.html) · [Certificate, family argument and checks](../../data/period-220/README.md) · [Shape index](https://lcww1.github.io/turmite-highway-atlas/shapes/9dd964f2fc73d04541ac.html) · [Coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html#LLRLRL)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRL/highway`, `LLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRL 220 -2 2 1076356750
```
<!-- /claim-evidence -->
