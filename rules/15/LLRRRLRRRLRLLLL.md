# LLRRRLRRRLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRRLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/84d419986f8216566764.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRRRLRLLLL](../../images/LLRRRLRRRLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 72,871 |
| Position and incoming heading | 72,872 |
| Full read/write event | 72,872 |
| Least period | 8,544 |
| Displacement (east, north) | (-18, +18) |

**Previously reported.** Volunteer 31,267 is the whole-word mirror. All three dated maps assign it to highway 1631. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31267&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L31268) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1166)

**Drawing and traversal.** 1,653 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 145,248 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRRRLRLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRRLRLLLL/highway`, `LLRRRLRRRLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRRLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRRLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRRLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRRLRLLLL 8544 -18 18 72872
```
<!-- /claim-evidence -->
