# LRLRRLRLLRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLLRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5974342cb3f884712432.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLLRRRRL](../../images/LRLRRLRLLRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 32,418,178 |
| Position and incoming heading | 32,418,179 |
| Full read/write event | 32,418,179 |
| Least period | 546 |
| Displacement (east, north) | (-3, +5) |

**Previously reported.** Volunteer 8,613 is the whole-word mirror. All three dated maps assign it to highway 591. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8613&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8614) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L548)

**Drawing and traversal.** 135 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 32,484,402 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLLRRRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLLRRRRL/highway`, `LRLRRLRLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLLRRRRL 546 -3 5 32418179
```
<!-- /claim-evidence -->
