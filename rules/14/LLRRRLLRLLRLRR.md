# LLRRRLLRLLRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c79eaf3dc2445facdaf7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLLRLRR](../../images/LLRRRLLRLLRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 11,313,940 |
| Position and incoming heading | 11,313,941 |
| Full read/write event | 11,313,941 |
| Least period | 272 |
| Displacement (east, north) | (+4, +0) |

**Previously reported.** Volunteer 13,468 is the literal spelling. All three dated maps assign it to highway 839. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=13468&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L13469) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L454)

**Drawing and traversal.** 29 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 11,419,920 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLLRLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLRLRR/highway`, `LLRRRLLRLLRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLRLRR` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLRLRR 272 4 0 11313941
```
<!-- /claim-evidence -->
