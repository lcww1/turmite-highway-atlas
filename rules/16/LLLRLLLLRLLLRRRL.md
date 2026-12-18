# LLLRLLLLRLLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRLLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6ce59b6717c6a1d832ea.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLLLRLLLRRRL](../../images/LLLRLLLLRLLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,914,153 |
| Position and incoming heading | 1,914,154 |
| Full read/write event | 1,914,249 |
| Least period | 1,868 |
| Displacement (east, north) | (-10, -10) |

**Previously reported.** Volunteer 36,599 is the whole-word mirror. All three dated maps assign it to highway 1828. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=36599&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L36600) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2160)

**Drawing and traversal.** 127 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,010,340 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLLLRLLLRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRLLLRRRL/highway`, `LLLRLLLLRLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRLLLRRRL 1868 -10 -10 1914249
```
<!-- /claim-evidence -->
