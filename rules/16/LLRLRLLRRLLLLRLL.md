# LLRLRLLRRLLLLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLRRLLLLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/40bd23e31389b9c43bad.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLRRLLLLRLL](../../images/LLRLRLLRRLLLLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,587,488 |
| Position and incoming heading | 2,587,489 |
| Full read/write event | 2,587,498 |
| Least period | 392 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 56,939 is the whole-word mirror. All three dated maps assign it to highway 2475. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=56939&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L56940) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1859)

**Drawing and traversal.** 88 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 2,810,248 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLRRLLLLRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLRRLLLLRLL/highway`, `LLRLRLLRRLLLLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLRRLLLLRLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLRRLLLLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLRRLLLLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLRRLLLLRLL 392 -2 -2 2587498
```
<!-- /claim-evidence -->
