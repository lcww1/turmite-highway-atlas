# LLLRLLRLRLRRRRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLRLRRRRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b12b6be8ff0a1312b3ec.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLRLRRRRLR](../../images/LLLRLLRLRLRRRRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 97,527,391 |
| Position and incoming heading | 97,527,392 |
| Full read/write event | 97,527,392 |
| Least period | 252 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 48,456 is the literal spelling. All three dated maps assign it to highway 2239. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=48456&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L48457) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1546)

**Drawing and traversal.** 47 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 97,542,396 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLRLRRRRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLRLRRRRLR/highway`, `LLLRLLRLRLRRRRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLRLRRRRLR` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLRLRRRRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLRLRRRRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLRLRRRRLR 252 2 2 97527392
```
<!-- /claim-evidence -->
