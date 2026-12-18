# LLRLRRLLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6be1ca37a72058443381.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLRLLL](../../images/LLRLRRLLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 248,583 |
| Position and incoming heading | 248,584 |
| Full read/write event | 248,591 |
| Least period | 168 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 7,627 is the whole-word mirror. All three dated maps assign it to highway 154. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7627&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7628) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L139)

**Drawing and traversal.** 52 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRRRRL matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L202) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 344,232 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLRLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLRLLL/highway`, `LLRLRRLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLRLLL 168 2 2 248591
```
<!-- /claim-evidence -->
