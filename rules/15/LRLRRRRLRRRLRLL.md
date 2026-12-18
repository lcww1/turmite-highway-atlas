# LRLRRRRLRRRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5fdbded22442109daac2.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRRRLRLL](../../images/LRLRRRRLRRRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 35,834,775 |
| Position and incoming heading | 35,834,776 |
| Full read/write event | 35,834,777 |
| Least period | 1,798 |
| Displacement (east, north) | (+3, +9) |

**Previously reported.** Volunteer 26,757 is the whole-word mirror. All three dated maps assign it to highway 1432. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=26757&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L26758) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1142)

**Drawing and traversal.** 369 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 36,057,614 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRRRLRLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRLRLL/highway`, `LRLRRRRLRRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRLRLL 1798 3 9 35834777
```
<!-- /claim-evidence -->
