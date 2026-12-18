# LLLLRLLLLLRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLLLRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/4e04eb0d5dfbd4b3d9d9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLLLRRLR](../../images/LLLLRLLLLLRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 401,795 |
| Position and incoming heading | 401,796 |
| Full read/write event | 401,797 |
| Least period | 324 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 11,280 is the literal spelling. All three dated maps assign it to highway 728. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11280&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11281) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L492)

**Drawing and traversal.** 68 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 663,876 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLLLRRLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLLLRRLR/highway`, `LLLLRLLLLLRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLLLRRLR` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLLLRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLLLRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLLLRRLR 324 -2 -2 401797
```
<!-- /claim-evidence -->
