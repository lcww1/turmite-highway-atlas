# LLLRLLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0184ab421d525d19b492.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLLLRLL](../../images/LLLRLLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,533,001,697 |
| Position and incoming heading | 4,533,001,698 |
| Full read/write event | 4,533,001,700 |
| Least period | 1,152 |
| Displacement (east, north) | (+4, +4) |

**Previously reported.** The Turmite Field Atlas records the literal blank start and all three onset clocks. The recorded physical stop was 4,600,000,000 moves. The atlas archived this physical period in v1.21.0. [Field Atlas](https://github.com/lcww1/turmite-field-atlas/blob/1506f68a20a89278f59c2d172ec7a8661a548bd4/data/short-sweep/two-trillion/families/data/stops.csv#L80) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/sweep/certificates.csv#L7)

**Drawing and traversal.** 135 edges per shortest spatial repeat. The v1.21.0 replay records this drawing and order. Historical priority remains open.

[Physical trace](../../data/traces/LLLRLLLLRLL.csv) · [Field Atlas follow-up](https://lcww1.github.io/turmite-highway-atlas/sweep.html#LLLRLLLLRLL) · [Verification](../../METHODS.md#eight-shorter-drawings) · [Sources](../../SOURCES.md#eight-shorter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRLL/highway`, `LLLRLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRLL 1152 4 4 4533001700
```
<!-- /claim-evidence -->
