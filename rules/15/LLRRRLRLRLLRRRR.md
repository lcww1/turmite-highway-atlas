# LLRRRLRLRLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/411d233c4d48b05be0e4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRLLRRRR](../../images/LLRRRLRLRLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 57,327 |
| Position and incoming heading | 57,328 |
| Full read/write event | 57,340 |
| Least period | 1,542 |
| Displacement (east, north) | (+7, +7) |

**Previously reported.** Volunteer 31,068 is the literal spelling. All three dated maps assign it to highway 1620. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31068&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L31069) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1140)

**Drawing and traversal.** 325 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 100,230 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRLLRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLLRRRR/highway`, `LLRRRLRLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLLRRRR 1542 7 7 57340
```
<!-- /claim-evidence -->
