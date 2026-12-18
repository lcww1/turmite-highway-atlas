# LLLRLLRRLRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3d531b6866fc58e6287f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRLRRLL](../../images/LLLRLLRRLRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 62,132,357 |
| Position and incoming heading | 62,132,358 |
| Full read/write event | 62,132,358 |
| Least period | 320 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 25,911 is the whole-word mirror. All three dated maps assign it to highway 1403. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25911&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25912) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L935)

**Drawing and traversal.** 74 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 62,259,520 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRLRRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLRRLL/highway`, `LLLRLLRRLRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLRRLL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLRRLL 320 2 -2 62132358
```
<!-- /claim-evidence -->
