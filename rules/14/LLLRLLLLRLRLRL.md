# LLLRLLLLRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLLLRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/978af276b451a8c0a61a.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLLLRLRLRL](../../images/LLLRLLLLRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 303,490 |
| Position and incoming heading | 303,491 |
| Full read/write event | 303,491 |
| Least period | 1,234 |
| Displacement (east, north) | (+7, -7) |

**Previously reported.** Volunteer 10,999 is the whole-word mirror. All three dated maps assign it to highway 709. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10999&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11000) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L595)

**Drawing and traversal.** 233 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 317,138 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLLLRLRLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLLLRLRLRL/highway`, `LLLRLLLLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLLLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLLLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLLLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLLLRLRLRL 1234 7 -7 303491
```
<!-- /claim-evidence -->
