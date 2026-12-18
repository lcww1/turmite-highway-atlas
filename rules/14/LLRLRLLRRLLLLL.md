# LLRLRLLRRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d684e1e829014643216a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLLL](../../images/LLRLRLLRRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,864 |
| Position and incoming heading | 11,865 |
| Full read/write event | 11,933 |
| Least period | 312 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 15,979 is the whole-word mirror. All three dated maps assign it to highway 309. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15979&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15980) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L486)

**Drawing and traversal.** 72 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLRRLLRRR matches the drawing and ordered cycle. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L522) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 20,280 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLLL/highway`, `LLRLRLLRRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLLL 312 -2 -2 11933
```
<!-- /claim-evidence -->
