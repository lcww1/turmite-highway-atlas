# LRLRLRLRRLLRRRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRRLLRRRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3545a1da1002191cc327.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRRLLRRRLL](../../images/LRLRLRLRRLLRRRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 367,575 |
| Position and incoming heading | 367,576 |
| Full read/write event | 367,576 |
| Least period | 976 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 50,773 is the whole-word mirror. All three dated maps assign it to highway 2296. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=50773&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L50774) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2081)

**Drawing and traversal.** 280 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 500,688 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRRLLRRRLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRRLLRRRLL/highway`, `LRLRLRLRRLLRRRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRRLLRRRLL` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRRLLRRRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRRLLRRRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRRLLRRRLL 976 6 6 367576
```
<!-- /claim-evidence -->
