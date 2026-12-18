# LLLRRLRLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6a5a699001234cefe1a3.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLRLLRRRL](../../images/LLLRRLRLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,364,317 |
| Position and incoming heading | 1,364,318 |
| Full read/write event | 1,364,320 |
| Least period | 2,158 |
| Displacement (east, north) | (-11, +11) |

**Previously reported.** Volunteer 4,519 is the whole-word mirror. All three dated maps assign it to highway 359. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=4519&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L4520) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L300)

**Drawing and traversal.** 408 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 1,759,946 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLRLLRRRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLRRRL/highway`, `LLLRRLRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLRRRL 2158 -11 11 1364320
```
<!-- /claim-evidence -->
