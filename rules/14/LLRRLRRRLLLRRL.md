# LLRRLRRRLLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLRRRLLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c046f0300f397d3af892.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLRRRLLLRRL](../../images/LLRRLRRRLLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 353,283 |
| Position and incoming heading | 353,284 |
| Full read/write event | 354,711 |
| Least period | 6,112 |
| Displacement (east, north) | (+0, -24) |

**Previously reported.** Volunteer 10,003 is the whole-word mirror. All three dated maps assign it to highway 660. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10003&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10004) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L615)

**Drawing and traversal.** 254 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 397,280 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLRRRLLLRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLRRRLLLRRL/highway`, `LLRRLRRRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLRRRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRLRRRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLRRRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLRRRLLLRRL 6112 0 -24 354711
```
<!-- /claim-evidence -->
