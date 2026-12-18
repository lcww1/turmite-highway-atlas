# LLRRRLRRLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e508ef3d79ac5617da84.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRRLRRRL](../../images/LLRRRLRRLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 438,478 |
| Position and incoming heading | 438,479 |
| Full read/write event | 438,480 |
| Least period | 152 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 4,387 is the whole-word mirror. All three dated maps assign it to highway 304. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4387&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4388) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L107)

**Drawing and traversal.** 36 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRLLRLLL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L298) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 467,096 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRRLRRRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLRRRL/highway`, `LLRRRLRRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLRRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLRRRL 152 2 -2 438480
```
<!-- /claim-evidence -->
