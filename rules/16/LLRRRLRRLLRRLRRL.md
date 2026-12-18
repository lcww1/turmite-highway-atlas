# LLRRRLRRLLRRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRRLLRRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/731c87708124e69acfab.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRRLLRRLRRL](../../images/LLRRRLRRLLRRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 6,313,576 |
| Position and incoming heading | 6,313,577 |
| Full read/write event | 6,313,675 |
| Least period | 204 |
| Displacement (east, north) | (+0, +2) |

**Previously reported.** Volunteer 37,667 is the whole-word mirror. All three dated maps assign it to highway 1880. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=37667&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L37668) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1236)

**Drawing and traversal.** 41 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 6,475,980 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRRLLRRLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRRLLRRLRRL/highway`, `LLRRRLRRLLRRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRRLLRRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRRLLRRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRRLLRRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRRLLRRLRRL 204 0 2 6313675
```
<!-- /claim-evidence -->
