# LRLRRLLLRLLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLLLRLLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3e56d803b2728b0c88bb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLLLRLLLRRL](../../images/LRLRRLLLRLLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,620,683 |
| Position and incoming heading | 2,620,684 |
| Full read/write event | 2,620,689 |
| Least period | 196 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 20,197 is the whole-word mirror. All three dated maps assign it to highway 1156. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=20197&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L20198) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L617)

**Drawing and traversal.** 46 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,810,052 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLLLRLLLRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLLLRLLLRRL/highway`, `LRLRRLLLRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLLLRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLLLRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLLLRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLLLRLLLRRL 196 -2 2 2620689
```
<!-- /claim-evidence -->
