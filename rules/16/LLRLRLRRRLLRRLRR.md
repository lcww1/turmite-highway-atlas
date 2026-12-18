# LLRLRLRRRLLRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRRLLRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e8ed993b45635758b86b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRRLLRRLRR](../../images/LLRLRLRRRLLRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 108,718 |
| Position and incoming heading | 108,719 |
| Full read/write event | 109,034 |
| Least period | 8,852 |
| Displacement (east, north) | (+36, +12) |

**Previously reported.** Volunteer 55,764 is the literal spelling. All three dated maps assign it to highway 2438. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=55764&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L55765) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2209)

**Drawing and traversal.** 1,330 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 150,484 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRRLLRRLRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRRLLRRLRR/highway`, `LLRLRLRRRLLRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRRLLRRLRR` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRRLLRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRRLLRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRRLLRRLRR 8852 36 12 109034
```
<!-- /claim-evidence -->
