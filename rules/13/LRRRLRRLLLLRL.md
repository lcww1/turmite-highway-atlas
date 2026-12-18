# LRRRLRRLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/16e7969dbffca3345b11.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLRRLLLLRL](../../images/LRRRLRRLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 8,222,269 |
| Position and incoming heading | 8,222,270 |
| Full read/write event | 8,222,271 |
| Least period | 374 |
| Displacement (east, north) | (+3, -3) |

**Previously reported.** Volunteer 6,033 is the whole-word mirror. All three dated maps assign it to highway 443. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6033&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6034) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L255)

**Drawing and traversal.** 83 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 8,298,177 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLRRLLLLRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLLLRL/highway`, `LRRRLRRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLLLRL 374 3 -3 8222271
```
<!-- /claim-evidence -->
