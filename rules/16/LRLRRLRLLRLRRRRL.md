# LRLRRLRLLRLRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRLRLLRLRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/13e4e58dd962aa10d86f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRLRLLRLRRRRL](../../images/LRLRRLRLLRLRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 7,668,328 |
| Position and incoming heading | 7,668,329 |
| Full read/write event | 7,668,330 |
| Least period | 1,404 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 34,213 is the whole-word mirror. All three dated maps assign it to highway 1740. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=34213&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L34214) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2142)

**Drawing and traversal.** 252 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 7,908,732 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRLRLLRLRRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRLRLLRLRRRRL/highway`, `LRLRRLRLLRLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRLRLLRLRRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRLRLLRLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRLRLLRLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRLRLLRLRRRRL 1404 6 6 7668330
```
<!-- /claim-evidence -->
