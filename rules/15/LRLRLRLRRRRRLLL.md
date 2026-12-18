# LRLRLRLRRRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/dae385b011e7538ba701.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRRRRLLL](../../images/LRLRLRLRRRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,041,978 |
| Position and incoming heading | 2,041,979 |
| Full read/write event | 2,041,991 |
| Least period | 66,742 |
| Displacement (east, north) | (+49, -99) |

**Previously reported.** Volunteer 28,757 is the whole-word mirror. All three dated maps assign it to highway 1516. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=28757&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L28758) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1173)

**Drawing and traversal.** 16,926 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 2,134,614 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRRRRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRRRRLLL/highway`, `LRLRLRLRRRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRRRRLLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRRRRLLL 66742 49 -99 2041991
```
<!-- /claim-evidence -->
