# LRLRRLRRRLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRRRLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c14ac09352bd5de30676.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRRRLLLLRL](../../images/LRLRRLRRRLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 53,604,763 |
| Position and incoming heading | 53,604,764 |
| Full read/write event | 53,604,984 |
| Least period | 258 |
| Displacement (east, north) | (-1, -3) |

**Previously reported.** Volunteer 24,101 is the whole-word mirror. All three dated maps assign it to highway 1330. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=24101&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L24102) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L845)

**Drawing and traversal.** 67 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 53,631,234 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRRRLLLLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRRRLLLLRL/highway`, `LRLRRLRRRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRRRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRRRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRRRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRRRLLLLRL 258 -1 -3 53604984
```
<!-- /claim-evidence -->
