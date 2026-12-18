# LLLRLRRRRLRLLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRRLRLLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/d7873445ee567ba39b75.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRRRLRLLLLL](../../images/LLLRLRRRRLRLLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 95,101,713 |
| Position and incoming heading | 95,101,714 |
| Full read/write event | 95,101,719 |
| Least period | 1,316 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 64,023 is the whole-word mirror. All three dated maps assign it to highway 2734. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=64023&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L64024) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2130)

**Drawing and traversal.** 244 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 95,455,042 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRRRLRLLLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRRLRLLLLL/highway`, `LLLRLRRRRLRLLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRRLRLLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRRLRLLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRRLRLLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRRLRLLLLL 1316 6 -6 95101719
```
<!-- /claim-evidence -->
