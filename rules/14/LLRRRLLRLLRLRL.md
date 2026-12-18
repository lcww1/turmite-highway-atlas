# LLRRRLLRLLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c79eaf3dc2445facdaf7.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLLRLRL](../../images/LLRRRLLRLLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 46,588,280 |
| Position and incoming heading | 46,588,281 |
| Full read/write event | 46,588,281 |
| Least period | 292 |
| Displacement (east, north) | (+0, -4) |

**Previously reported.** Volunteer 11,107 is the whole-word mirror. All three dated maps assign it to highway 726. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11107&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L11108) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L472)

**Drawing and traversal.** 29 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 46,645,540 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLLRLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLLRLRL/highway`, `LLRRRLLRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLLRLRL 292 0 -4 46588281
```
<!-- /claim-evidence -->
