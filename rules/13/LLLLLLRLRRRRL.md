# LLLLLLRLRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLRLRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLRLRRRRL](../../images/LLLLLLRLRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,401,760 |
| Position and incoming heading | 4,401,761 |
| Full read/write event | 4,401,761 |
| Least period | 600 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 4,287 is the whole-word mirror. All three dated maps assign it to highway 349. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4287&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4288) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L276)

**Drawing and traversal.** 52 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLLLRRLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L63) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 4,915,800 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLRLRRRRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLRLRRRRL/highway`, `LLLLLLRLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLRLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLLRLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLRLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLRLRRRRL 600 -2 -2 4401761
```
<!-- /claim-evidence -->
