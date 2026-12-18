# LRRLRLRRLRLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRRLRLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/83c9ba9dae003883fd7f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLRRLRLLRRRL](../../images/LRRLRLRRLRLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 94,886,069 |
| Position and incoming heading | 94,886,070 |
| Full read/write event | 94,886,070 |
| Least period | 164 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 36,137 is the whole-word mirror. All three dated maps assign it to highway 1830. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=36137&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L36138) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L937)

**Drawing and traversal.** 40 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 95,051,940 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLRRLRLLRRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRRLRLLRRRL/highway`, `LRRLRLRRLRLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRRLRLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRRLRLRRLRLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRRLRLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRRLRLLRRRL 164 -2 -2 94886070
```
<!-- /claim-evidence -->
