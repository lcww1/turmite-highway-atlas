# LRRLLRLRLLLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLLRLRLLLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0da159e00caa03daef72.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLLRLRLLLLLLRL](../../images/LRRLLRLRLLLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,849,786 |
| Position and incoming heading | 2,849,787 |
| Full read/write event | 2,849,790 |
| Least period | 372 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 48,985 is the whole-word mirror. All three dated maps assign it to highway 6730. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=48985&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L48986) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1834)

**Drawing and traversal.** 141 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 3,047,796 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLLRLRLLLLLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLLRLRLLLLLLRL/highway`, `LRRLLRLRLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLLRLRLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LRRLLRLRLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLLRLRLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLLRLRLLLLLLRL 372 -2 2 2849790
```
<!-- /claim-evidence -->
