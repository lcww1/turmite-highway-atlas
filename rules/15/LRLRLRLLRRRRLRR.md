# LRLRLRLLRRRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLLRRRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3b9161ba02e32bff6fc7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLLRRRRLRR](../../images/LRLRLRLLRRRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,523,546 |
| Position and incoming heading | 21,523,547 |
| Full read/write event | 21,523,556 |
| Least period | 11,830 |
| Displacement (east, north) | (+7, +31) |

**Previously reported.** Volunteer 28,458 is the literal spelling. All three dated maps assign it to highway 1505. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28458&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L28459) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1169)

**Drawing and traversal.** 2,254 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 21,846,188 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLLRRRRLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLLRRRRLRR/highway`, `LRLRLRLLRRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLLRRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLLRRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLLRRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLLRRRRLRR 11830 7 31 21523556
```
<!-- /claim-evidence -->
