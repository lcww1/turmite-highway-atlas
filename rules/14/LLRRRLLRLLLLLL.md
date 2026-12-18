# LLRRRLLRLLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/504c147b42e021eb2288.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLLLLLL](../../images/LLRRRLLRLLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,721,157 |
| Position and incoming heading | 4,721,158 |
| Full read/write event | 4,721,242 |
| Least period | 320 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 16,227 is the whole-word mirror. All three dated maps assign it to highway 978. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=16227&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L16228) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L489)

**Drawing and traversal.** 76 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRLLRRRL matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L96) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 4,915,520 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLLLLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLLLL/highway`, `LLRRRLLRLLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLLLL 320 2 -2 4721242
```
<!-- /claim-evidence -->
