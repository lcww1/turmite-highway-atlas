# LRLRLRRLLLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/9049056195a888f7dc89.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRLRRL](../../images/LRLRLRRLLLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 187,170 |
| Position and incoming heading | 187,171 |
| Full read/write event | 187,171 |
| Least period | 660 |
| Displacement (east, north) | (+0, +8) |

**Previously reported.** Volunteer 19,349 is the whole-word mirror. All three dated maps assign it to highway 1120. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=19349&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L19350) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1071)

**Drawing and traversal.** 175 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 338,580 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRLRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRLRRL/highway`, `LRLRLRRLLLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRLRRL 660 0 8 187171
```
<!-- /claim-evidence -->
