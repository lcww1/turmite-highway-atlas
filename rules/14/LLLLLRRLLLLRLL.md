# LLLLLRRLLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRRLLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/697652721ca30b1e9438.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRRLLLLRLL](../../images/LLLLLRRLLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 12,057,549 |
| Position and incoming heading | 12,057,550 |
| Full read/write event | 12,057,550 |
| Least period | 5,164 |
| Displacement (east, north) | (-10, -10) |

**Previously reported.** Volunteer 14,239 is the whole-word mirror. All three dated maps assign it to highway 878. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14239&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14240) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L614)

**Drawing and traversal.** 408 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 12,327,148 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRRLLLLRLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRRLLLLRLL/highway`, `LLLLLRRLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRRLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLLLLRRLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRRLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRRLLLLRLL 5164 -10 -10 12057550
```
<!-- /claim-evidence -->
