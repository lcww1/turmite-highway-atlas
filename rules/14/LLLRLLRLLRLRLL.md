# LLLRLLRLLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRLLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b81b5cbf417c3e411656.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRLLRLRLL](../../images/LLLRLLRLLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 840,752 |
| Position and incoming heading | 840,753 |
| Full read/write event | 840,929 |
| Least period | 224 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 13,751 is the whole-word mirror. All three dated maps assign it to highway 855. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13751&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13752) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L398)

**Drawing and traversal.** 48 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 917,728 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRLLRLRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRLLRLRLL/highway`, `LLLRLLRLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRLLRLRLL 224 -2 -2 840929
```
<!-- /claim-evidence -->
