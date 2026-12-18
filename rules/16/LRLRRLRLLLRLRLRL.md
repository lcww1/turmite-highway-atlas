# LRLRRLRLLLRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLLLRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/33d98dde67b5fe7c5abb.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLLLRLRLRL](../../images/LRLRRLRLLLRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 15,925 |
| Position and incoming heading | 15,926 |
| Full read/write event | 15,926 |
| Least period | 4,696 |
| Displacement (east, north) | (+22, +18) |

**Previously reported.** Volunteer 43,941 is the whole-word mirror. All three dated maps assign it to highway 2084. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=43941&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L43942) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2201)

**Drawing and traversal.** 1,315 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 23,480 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLLLRLRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLLLRLRLRL/highway`, `LRLRRLRLLLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLLLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLLLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLLLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLLLRLRLRL 4696 22 18 15926
```
<!-- /claim-evidence -->
