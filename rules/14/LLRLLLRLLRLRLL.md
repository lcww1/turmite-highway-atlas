# LLRLLLRLLRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLLRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/fa6e533174ef93895e04.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRLLRLRLL](../../images/LLRLLLRLLRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 26,083,543 |
| Position and incoming heading | 26,083,544 |
| Full read/write event | 26,083,565 |
| Least period | 1,234 |
| Displacement (east, north) | (-9, +9) |

**Previously reported.** Volunteer 13,755 is the whole-word mirror. All three dated maps assign it to highway 867. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13755&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13756) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L596)

**Drawing and traversal.** 250 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 26,151,014 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRLLRLRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLLRLRLL/highway`, `LLRLLLRLLRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLLRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLLRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLLRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLLRLRLL 1234 -9 9 26083565
```
<!-- /claim-evidence -->
