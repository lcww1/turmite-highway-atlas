# LLRLRRLRLLRRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLRRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/4e69473b3509a43d2723.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLRRLRLL](../../images/LLRLRRLRLLRRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,271,273 |
| Position and incoming heading | 3,271,274 |
| Full read/write event | 3,271,274 |
| Least period | 1,968 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 54,091 is the whole-word mirror. All three dated maps assign it to highway 2392. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=54091&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L54092) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2163)

**Drawing and traversal.** 177 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 3,696,560 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLRRLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLRRLRLL/highway`, `LLRLRRLRLLRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLRRLRLL 1968 6 -6 3271274
```
<!-- /claim-evidence -->
