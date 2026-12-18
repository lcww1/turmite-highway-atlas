# LLRLRLLLRLLLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLLLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/78c9f17faa973cfa51a9.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLLLLRRL](../../images/LLRLRLLLRLLLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 91,294,374 |
| Position and incoming heading | 91,294,375 |
| Full read/write event | 91,294,379 |
| Least period | 312 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 40,683 is the whole-word mirror. All three dated maps assign it to highway 12659. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=40683&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L40684) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1734)

**Drawing and traversal.** 73 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 91,373,880 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLLLLRRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLLLLRRL/highway`, `LLRLRLLLRLLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLLLLRRL 312 -2 -2 91294379
```
<!-- /claim-evidence -->
