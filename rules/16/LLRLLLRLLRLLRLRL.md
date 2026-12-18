# LLRLLLRLLRLLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLLRLLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/56b0d958b0cf8fee2c37.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRLLRLLRLRL](../../images/LLRLLLRLLRLLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 310,475 |
| Position and incoming heading | 310,476 |
| Full read/write event | 310,479 |
| Least period | 5,706 |
| Displacement (east, north) | (-15, -21) |

**Previously reported.** Volunteer 44,475 is the whole-word mirror. All three dated maps assign it to highway 2101. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=44475&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L44476) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2206)

**Drawing and traversal.** 918 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 370,890 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRLLRLLRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLLRLLRLRL/highway`, `LLRLLLRLLRLLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLLRLLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLLRLLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLLRLLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLLRLLRLRL 5706 -15 -21 310479
```
<!-- /claim-evidence -->
