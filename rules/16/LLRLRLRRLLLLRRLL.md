# LLRLRLRRLLLLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/61d340207c9f2f6cf553.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRLLLLRRLL](../../images/LLRLRLRRLLLLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 90,500,983 |
| Position and incoming heading | 90,500,984 |
| Full read/write event | 90,500,984 |
| Least period | 284 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 53,035 is the whole-word mirror. All three dated maps assign it to highway 1449. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=53035&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L53036) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1665)

**Drawing and traversal.** 86 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 90,734,876 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRLLLLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLLRRLL/highway`, `LLRLRLRRLLLLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLLRRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLLRRLL 284 2 -2 90500984
```
<!-- /claim-evidence -->
