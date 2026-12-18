# LRLRRRRLRRLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/12b1997f0c8481d7d779.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRRLLRL](../../images/LRLRRRRLRRLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 107,168 |
| Position and incoming heading | 107,169 |
| Full read/write event | 107,170 |
| Least period | 270 |
| Displacement (east, north) | (+1, +3) |

**Previously reported.** Volunteer 11,397 is the whole-word mirror. All three dated maps assign it to highway 738. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11397&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11398) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L453)

**Drawing and traversal.** 52 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 138,510 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRRLLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRLLRL/highway`, `LRLRRRRLRRLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRLLRL 270 1 3 107170
```
<!-- /claim-evidence -->
