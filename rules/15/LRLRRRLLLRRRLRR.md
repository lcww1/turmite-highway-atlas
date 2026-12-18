# LRLRRRLLLRRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLLRRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6d40f846a6c2ec61755c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLLLRRRLRR](../../images/LRLRRRLLLRRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 224,307 |
| Position and incoming heading | 224,308 |
| Full read/write event | 224,308 |
| Least period | 186 |
| Displacement (east, north) | (+3, -1) |

**Previously reported.** Volunteer 28,218 is the literal spelling. All three dated maps assign it to highway 1495. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28218&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L28219) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L578)

**Drawing and traversal.** 44 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 317,626 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLLLRRRLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLLRRRLRR/highway`, `LRLRRRLLLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLLRRRLRR 186 3 -1 224308
```
<!-- /claim-evidence -->
