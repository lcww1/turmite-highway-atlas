# LLRLLLRRRLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRRLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/adde39270902c70ad7ff.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRRRLLLR](../../images/LLRLLLRRRLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 15,903,907 |
| Position and incoming heading | 15,903,908 |
| Full read/write event | 15,903,909 |
| Least period | 244 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 4,548 is the literal spelling. All three dated maps assign it to highway 368. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4548&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4549) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L215)

**Drawing and traversal.** 61 edges per shortest spatial repeat. Tim McNamara’s published cycle for RRLRRRLLLR matches the drawing with a different order. [Comparison source](https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/experiments/archive/2026-10-highway-preconditions/results/seeds.tsv#L107) [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 15,991,028 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRRRLLLR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRRLLLR/highway`, `LLRLLLRRRLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRRLLLR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRRLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRRLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRRLLLR 244 2 2 15903909
```
<!-- /claim-evidence -->
