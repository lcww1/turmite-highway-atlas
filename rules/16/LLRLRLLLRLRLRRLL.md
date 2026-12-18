# LLRLRLLLRLRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6ec9066d8d5dff1fd257.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLRLRRLL](../../images/LLRLRLLLRLRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 23,065,860 |
| Position and incoming heading | 23,065,861 |
| Full read/write event | 23,065,875 |
| Least period | 228 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 51,947 is the whole-word mirror. All three dated maps assign it to highway 1114. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=51947&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L51948) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1430)

**Drawing and traversal.** 60 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 23,113,956 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLRLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRLRRLL/highway`, `LLRLRLLLRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRLRRLL 228 2 2 23065875
```
<!-- /claim-evidence -->
