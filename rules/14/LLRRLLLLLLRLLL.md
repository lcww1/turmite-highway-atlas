# LLRRLLLLLLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLLLLLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1a2e61266f75a18a1a31.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLLLLLLRLLL](../../images/LLRRLLLLLLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 32,531,385 |
| Position and incoming heading | 32,531,386 |
| Full read/write event | 32,531,426 |
| Least period | 1,832 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 15,347 is the whole-word mirror. All three dated maps assign it to highway 944. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15347&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15348) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L602)

**Drawing and traversal.** 188 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRRRRRRLLRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L182) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 32,831,238 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLLLLLLRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLLLLLRLLL/highway`, `LLRRLLLLLLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLLLLLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLLLLLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLLLLLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLLLLLRLLL 1832 6 -6 32531426
```
<!-- /claim-evidence -->
