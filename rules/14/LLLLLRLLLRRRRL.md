# LLLLLRLLLRRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLLRLLLRRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a6f21fb1c6972b57bc59.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLLRLLLRRRRL](../../images/LLLLLRLLLRRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,536,297 |
| Position and incoming heading | 9,536,298 |
| Full read/write event | 9,536,503 |
| Least period | 432 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 8,671 is the whole-word mirror. All three dated maps assign it to highway 585. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=8671&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L8672) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L527)

**Drawing and traversal.** 64 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 9,732,528 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLLRLLLRRRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLLRLLLRRRRL/highway`, `LLLLLRLLLRRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLLRLLLRRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLLRLLLRRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLLRLLLRRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLLRLLLRRRRL 432 -2 -2 9536503
```
<!-- /claim-evidence -->
