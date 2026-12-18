# LRLRLLLRLLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLLLRLLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/be3f2b1c714b2651222c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLLLRLLLRRRL](../../images/LRLRLLLRLLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 887,302 |
| Position and incoming heading | 887,303 |
| Full read/write event | 887,304 |
| Least period | 1,314 |
| Displacement (east, north) | (-7, +11) |

**Previously reported.** Volunteer 18,293 is the whole-word mirror. All three dated maps assign it to highway 1069. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=18293&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L18294) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1129)

**Drawing and traversal.** 274 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,071,624 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLLLRLLLRRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLLLRLLLRRRL/highway`, `LRLRLLLRLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLLLRLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLLLRLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLLLRLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLLLRLLLRRRL 1314 -7 11 887304
```
<!-- /claim-evidence -->
