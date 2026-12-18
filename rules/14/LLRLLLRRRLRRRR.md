# LLRLLLRRRLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRRRLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/eaf84c418174dda3c9f9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRRRLRRRR](../../images/LLRLLLRRRLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 21,594,531 |
| Position and incoming heading | 21,594,532 |
| Full read/write event | 21,594,543 |
| Least period | 212 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 15,812 is the literal spelling. All three dated maps assign it to highway 759. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15812&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15813) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L381)

**Drawing and traversal.** 68 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 21,709,012 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRRRLRRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRRRLRRRR/highway`, `LLRLLLRRRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRRRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLLLRRRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRRRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRRRLRRRR 212 -2 -2 21594543
```
<!-- /claim-evidence -->
