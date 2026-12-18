# LRLRRRRRLRRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRRLRRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2b3d7cc9d625dc4574fc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRRLRRLLRL](../../images/LRLRRRRRLRRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 86,052,848 |
| Position and incoming heading | 86,052,849 |
| Full read/write event | 86,052,849 |
| Least period | 318 |
| Displacement (east, north) | (-3, +1) |

**Previously reported.** Volunteer 22,789 is the whole-word mirror. All three dated maps assign it to highway 1273. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=22789&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L22790) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L934)

**Drawing and traversal.** 64 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 86,075,710 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRRLRRLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRRLRRLLRL/highway`, `LRLRRRRRLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRRLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRRLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRRLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRRLRRLLRL 318 -3 1 86052849
```
<!-- /claim-evidence -->
