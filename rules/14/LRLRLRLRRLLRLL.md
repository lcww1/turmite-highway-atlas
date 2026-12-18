# LRLRLRLRRLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b619be2c499221a2406e.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLLRLL](../../images/LRLRLRLRRLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,001,321 |
| Position and incoming heading | 4,001,322 |
| Full read/write event | 4,001,322 |
| Least period | 666 |
| Displacement (east, north) | (+3, -9) |

**Previously reported.** Volunteer 13,909 is the whole-word mirror. All three dated maps assign it to highway 862. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13909&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13910) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L559)

**Drawing and traversal.** 207 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 4,111,514 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLLRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLLRLL/highway`, `LRLRLRLRRLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLLRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLLRLL 666 3 -9 4001322
```
<!-- /claim-evidence -->
