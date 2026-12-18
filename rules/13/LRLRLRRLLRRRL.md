# LRLRLRRLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fc05739f38e86e1187fe.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLRRRL](../../images/LRLRLRRLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 81,813,274 |
| Position and incoming heading | 81,813,275 |
| Full read/write event | 81,813,319 |
| Least period | 184 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 4,501 is the whole-word mirror. All three dated maps assign it to highway 391. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4501&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4502) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L158)

**Drawing and traversal.** 51 edges per shortest spatial repeat. Tim McNamara’s published cycle for RLRLRLLRLLL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L153) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 81,961,144 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLRRRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRRRL/highway`, `LRLRLRRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRRRL 184 -2 -2 81813319
```
<!-- /claim-evidence -->
