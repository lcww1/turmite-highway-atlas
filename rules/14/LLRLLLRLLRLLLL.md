# LLRLLLRLLRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLLRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a7fb432e62e11a4fcc1b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRLLRLLLL](../../images/LLRLLLRLLRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,203,530 |
| Position and incoming heading | 5,203,531 |
| Full read/write event | 5,203,537 |
| Least period | 742 |
| Displacement (east, north) | (-5, -5) |

**Previously reported.** Volunteer 15,803 is the whole-word mirror. All three dated maps assign it to highway 961. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15803&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15804) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L568)

**Drawing and traversal.** 134 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 5,243,414 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRLLRLLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLLRLLLL/highway`, `LLRLLLRLLRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLLRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLLRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLLRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLLRLLLL 742 -5 -5 5203537
```
<!-- /claim-evidence -->
