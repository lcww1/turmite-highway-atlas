# LLLRLRRRLLRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLRRRLLRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a2d99b8188db0387a696.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLRRRLLRLRLLL](../../images/LLLRLRRRLLRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 106,907 |
| Position and incoming heading | 106,908 |
| Full read/write event | 106,908 |
| Least period | 494 |
| Displacement (east, north) | (+3, +3) |

**Previously reported.** Volunteer 60,183 is the whole-word mirror. All three dated maps assign it to highway 2588. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=60183&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L60184) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1953)

**Drawing and traversal.** 90 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 126,958 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLRRRLLRLRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLRRRLLRLRLLL/highway`, `LLLRLRRRLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLRRRLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRLRRRLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLRRRLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLRRRLLRLRLLL 494 3 3 106908
```
<!-- /claim-evidence -->
