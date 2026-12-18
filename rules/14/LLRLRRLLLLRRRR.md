# LLRLRRLLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/54f973cf2293d48bfa47.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLLLRRRR](../../images/LLRLRRLLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 37,660 |
| Position and incoming heading | 37,661 |
| Full read/write event | 37,898 |
| Least period | 552 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 15,412 is the literal spelling. All three dated maps assign it to highway 782. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15412&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15413) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L551)

**Drawing and traversal.** 148 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 71,208 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLLLRRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLLLRRRR/highway`, `LLRLRRLLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLLLRRRR 552 -2 2 37898
```
<!-- /claim-evidence -->
