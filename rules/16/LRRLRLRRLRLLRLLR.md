# LRRLRLRRLRLLRLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLRLLRLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/83c9ba9dae003883fd7f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLRRLRLLRLLR](../../images/LRRLRLRRLRLLRLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 275,616 |
| Position and incoming heading | 275,617 |
| Full read/write event | 275,621 |
| Least period | 152 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 37,590 is the literal spelling. All three dated maps assign it to highway 1499. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37590&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L37591) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L835)

**Drawing and traversal.** 40 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 311,448 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLRRLRLLRLLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLRLLRLLR/highway`, `LRRLRLRRLRLLRLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLRLLRLLR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLRLLRLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLRLLRLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLRLLRLLR 152 2 2 275621
```
<!-- /claim-evidence -->
