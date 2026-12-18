# LRLRLRLRRRLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/99ef7ea5fb46461677f1.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRRLRRRR](../../images/LRLRLRLRRRLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 31,538,679 |
| Position and incoming heading | 31,538,680 |
| Full read/write event | 31,538,705 |
| Least period | 690 |
| Displacement (east, north) | (+1, -7) |

**Previously reported.** Volunteer 31,658 is the literal spelling. All three dated maps assign it to highway 1647. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31658&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L31659) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1076)

**Drawing and traversal.** 212 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 31,644,440 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRRLRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRLRRRR/highway`, `LRLRLRLRRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRLRRRR 690 1 -7 31538705
```
<!-- /claim-evidence -->
