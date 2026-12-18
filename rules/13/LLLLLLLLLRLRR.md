# LLLLLLLLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLLLLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/adde39270902c70ad7ff.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLLLLLRLRR](../../images/LLLLLLLLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 38,911,993 |
| Position and incoming heading | 38,911,994 |
| Full read/write event | 38,911,995 |
| Least period | 688 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 6,656 is the literal spelling. All three dated maps assign it to highway 485. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6656&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6657) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L280)

**Drawing and traversal.** 61 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRRRLLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L107) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 39,453,360 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLLLLLRLRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLLLLLRLRR/highway`, `LLLLLLLLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLLLLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLLLLLLLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLLLLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLLLLLRLRR 688 2 2 38911995
```
<!-- /claim-evidence -->
