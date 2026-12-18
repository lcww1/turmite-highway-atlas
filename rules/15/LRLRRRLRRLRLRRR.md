# LRLRRRLRRLRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/23cdaa63168387563c84.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRRLRLRRR](../../images/LRLRRRLRRLRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,855,098 |
| Position and incoming heading | 1,855,099 |
| Full read/write event | 1,855,099 |
| Least period | 984 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 30,138 is the literal spelling. All three dated maps assign it to highway 1572. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30138&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30139) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1103)

**Drawing and traversal.** 197 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,184,152 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRRLRLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLRLRRR/highway`, `LRLRRRLRRLRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLRLRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLRLRRR 984 6 -6 1855099
```
<!-- /claim-evidence -->
