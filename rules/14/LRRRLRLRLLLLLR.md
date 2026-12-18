# LRRRLRLRLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRLRLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/06df54992e352fbd8fa6.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLRLRLLLLLR](../../images/LRRRLRLRLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 396,597 |
| Position and incoming heading | 396,598 |
| Full read/write event | 396,598 |
| Least period | 144 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 8,366 is the literal spelling. All three dated maps assign it to highway 307. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8366&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8367) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L208)

**Drawing and traversal.** 33 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 442,512 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLRLRLLLLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRLRLLLLLR/highway`, `LRRRLRLRLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRLRLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRRRLRLRLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRLRLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRLRLLLLLR 144 -2 -2 396598
```
<!-- /claim-evidence -->
