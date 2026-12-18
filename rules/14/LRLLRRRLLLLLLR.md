# LRLLRRRLLLLLLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLLRRRLLLLLLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/cdafe53f2433594e438f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLLRRRLLLLLLR](../../images/LRLLRRRLLLLLLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 13,492,519 |
| Position and incoming heading | 13,492,520 |
| Full read/write event | 13,492,520 |
| Least period | 2,064 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 8,306 is the literal spelling. All three dated maps assign it to highway 570. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8306&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8307) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L604)

**Drawing and traversal.** 359 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 13,740,048 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLLRRRLLLLLLR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLLRRRLLLLLLR/highway`, `LRLLRRRLLLLLLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLLRRRLLLLLLR` in the evidence tables.

`python3 tools/evidence.py LRLLRRRLLLLLLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLLRRRLLLLLLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLLRRRLLLLLLR 2064 -6 -6 13492520
```
<!-- /claim-evidence -->
