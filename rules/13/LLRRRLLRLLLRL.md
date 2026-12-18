# LLRRRLLRLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/45f401a31d4f474f5809.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLLLRL](../../images/LLRRRLLRLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 101,426 |
| Position and incoming heading | 101,427 |
| Full read/write event | 101,427 |
| Least period | 358 |
| Displacement (east, north) | (+3, +3) |

**Previously reported.** Volunteer 5,987 is the whole-word mirror. All three dated maps assign it to highway 438. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=5987&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L5988) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L250)

**Drawing and traversal.** 87 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 183,654 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLLLRL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLLRL/highway`, `LLRRRLLRLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLLRL 358 3 3 101427
```
<!-- /claim-evidence -->
