# LLLRRRLLRRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/b0befdae2f7c9a8cfdd5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRRRLLLL](../../images/LLLRRRLLRRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 587,072 |
| Position and incoming heading | 587,073 |
| Full read/write event | 587,078 |
| Least period | 1,440 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 30,919 is the whole-word mirror. All three dated maps assign it to highway 1612. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30919&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30920) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1134)

**Drawing and traversal.** 248 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 738,720 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRRRLLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRRLLLL/highway`, `LLLRRRLLRRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRRLLLL 1440 -6 -6 587078
```
<!-- /claim-evidence -->
