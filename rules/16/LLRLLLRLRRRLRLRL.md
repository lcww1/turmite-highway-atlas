# LLRLLLRLRRRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLLLRLRRRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a7f294dc11b74e63fe29.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLLLRLRRRLRLRL](../../images/LLRLLLRLRRRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 69,850,185 |
| Position and incoming heading | 69,850,186 |
| Full read/write event | 69,850,195 |
| Least period | 768 |
| Displacement (east, north) | (+2, +6) |

**Previously reported.** Volunteer 43,195 is the whole-word mirror. All three dated maps assign it to highway 2071. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=43195&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L43196) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2051)

**Drawing and traversal.** 145 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 69,862,144 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLLLRLRRRLRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLLLRLRRRLRLRL/highway`, `LLRLLLRLRRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLLLRLRRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLLLRLRRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLLLRLRRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLLLRLRRRLRLRL 768 2 6 69850195
```
<!-- /claim-evidence -->
