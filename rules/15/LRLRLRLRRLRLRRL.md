# LRLRLRLRRLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3e47ccae8b17269f1a39.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLRLRRL](../../images/LRLRLRLRRLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,945,354 |
| Position and incoming heading | 3,945,355 |
| Full read/write event | 3,945,355 |
| Least period | 834 |
| Displacement (east, north) | (+7, +1) |

**Previously reported.** Volunteer 19,029 is the whole-word mirror. All three dated maps assign it to highway 1105. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=19029&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L19030) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1092)

**Drawing and traversal.** 242 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 4,087,902 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLRLRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLRLRRL/highway`, `LRLRLRLRRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLRLRRL 834 7 1 3945355
```
<!-- /claim-evidence -->
