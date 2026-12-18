# LRLRRLRLRRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLRRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6b87bcb2ec9b92f1581e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLRRLRLRL](../../images/LRLRRLRLRRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,142,284 |
| Position and incoming heading | 2,142,285 |
| Full read/write event | 2,142,291 |
| Least period | 542 |
| Displacement (east, north) | (-1, +7) |

**Previously reported.** Volunteer 21,669 is the whole-word mirror. All three dated maps assign it to highway 1217. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=21669&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L21670) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1045)

**Drawing and traversal.** 175 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,180,922 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLRRLRLRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLRRLRLRL/highway`, `LRLRRLRLRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLRRLRLRL 542 -1 7 2142291
```
<!-- /claim-evidence -->
