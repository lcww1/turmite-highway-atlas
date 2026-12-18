# LLRLRRRLRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRRLRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/385b8bd9123041dd9d36.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRRLRRLLL](../../images/LLRLRRRLRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 18,354,551 |
| Position and incoming heading | 18,354,552 |
| Full read/write event | 18,357,436 |
| Least period | 63,500 |
| Displacement (east, north) | (+84, +84) |

**Previously reported.** Volunteer 7,307 is the whole-word mirror. All three dated maps assign it to highway 516. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7307&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7308) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L304)

**Drawing and traversal.** 4,413 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 19,079,500 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRRLRRLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRRLRRLLL/highway`, `LLRLRRRLRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRRLRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRRLRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRRLRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRRLRRLLL 63500 84 84 18357436
```
<!-- /claim-evidence -->
