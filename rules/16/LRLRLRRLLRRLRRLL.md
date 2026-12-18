# LRLRLRRLLRRLRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRRLRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/21bfbd383fe687a59855.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLRRLRRLL](../../images/LRLRLRRLLRRLRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 367,489 |
| Position and incoming heading | 367,490 |
| Full read/write event | 367,490 |
| Least period | 708 |
| Displacement (east, north) | (+0, +8) |

**Previously reported.** Volunteer 51,605 is the whole-word mirror. All three dated maps assign it to highway 2321. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=51605&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L51606) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2029)

**Drawing and traversal.** 215 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 544,452 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLRRLRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRRLRRLL/highway`, `LRLRLRRLLRRLRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRRLRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRRLRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRRLRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRRLRRLL 708 0 8 367490
```
<!-- /claim-evidence -->
