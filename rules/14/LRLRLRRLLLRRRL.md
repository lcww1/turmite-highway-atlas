# LRLRLRRLLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fb760d04742e703cf339.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLLRRRL](../../images/LRLRLRRLLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,117,608 |
| Position and incoming heading | 11,117,609 |
| Full read/write event | 11,117,615 |
| Least period | 218 |
| Displacement (east, north) | (-3, +1) |

**Previously reported.** Volunteer 9,109 is the whole-word mirror. All three dated maps assign it to highway 611. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9109&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9110) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L387)

**Drawing and traversal.** 68 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 11,236,204 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLLRRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLLRRRL/highway`, `LRLRLRRLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLLRRRL 218 -3 1 11117615
```
<!-- /claim-evidence -->
