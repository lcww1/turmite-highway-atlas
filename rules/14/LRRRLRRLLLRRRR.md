# LRRRLRRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRRLRRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/dc90b734d7c94399d220.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRRLRRLLLRRRR](../../images/LRRRLRRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 2,427,949 |
| Position and incoming heading | 2,427,950 |
| Full read/write event | 2,427,953 |
| Least period | 326 |
| Displacement (east, north) | (+3, -3) |

**Previously reported.** Volunteer 15,470 is the literal spelling. All three dated maps assign it to highway 947. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15470&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15471) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L495)

**Drawing and traversal.** 81 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 2,559,640 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRRLRRLLLRRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRRLRRLLLRRRR/highway`, `LRRRLRRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRRLRRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRRRLRRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRRLRRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRRLRRLLLRRRR 326 3 -3 2427953
```
<!-- /claim-evidence -->
