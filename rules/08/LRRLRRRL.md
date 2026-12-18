# LRRLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3df1b2f11fd4f8af9a51.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRRRL](../../images/LRRLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 284,915,644,005 |
| Position and incoming heading | 284,915,644,006 |
| Full read/write event | 284,915,644,006 |
| Least period | 188 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** The Turmite Field Atlas records the literal blank start and all three onset clocks. The recorded physical stop was 284,918,183,083 moves. The atlas archived this physical period in v1.21.0. [Field Atlas](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/trillion/late/highways.csv#L2) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/sweep/certificates.csv#L5)

**Drawing and traversal.** 52 edges per shortest spatial repeat. The v1.21.0 replay records this drawing and order. Historical priority remains open.

[Physical trace](../../data/traces/LRRLRRRL.csv) · [Field Atlas follow-up](https://lcww1.github.io/turmite-highway-atlas/sweep.html#LRRLRRRL) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRRRL/highway`, `LRRLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRRRL` in the evidence tables.

`python3 tools/evidence.py LRRLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRRRL 188 -2 2 284915644006
```
<!-- /claim-evidence -->
