# LLRRRLLLRRLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLRRLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/7a98ea51bc5671e5580a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLRRLLLRLL](../../images/LLRRRLLLRRLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 38,648,512 |
| Position and incoming heading | 38,648,513 |
| Full read/write event | 38,648,513 |
| Least period | 948 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 56,547 is the whole-word mirror. All three dated maps assign it to highway 2468. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=56547&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L56548) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2079)

**Drawing and traversal.** 88 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 38,669,236 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLRRLLLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLRRLLLRLL/highway`, `LLRRRLLLRRLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLRRLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLRRLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLRRLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLRRLLLRLL 948 6 6 38648513
```
<!-- /claim-evidence -->
