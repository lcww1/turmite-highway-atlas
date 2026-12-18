# LLRLRLLLRRRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/2a87f52df38b7a11a9fd.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRRRLRLRL](../../images/LLRLRLLLRRRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,171,682 |
| Position and incoming heading | 4,171,683 |
| Full read/write event | 4,171,983 |
| Least period | 732 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 43,243 is the whole-word mirror. All three dated maps assign it to highway 2062. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=43243&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L43244) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2037)

**Drawing and traversal.** 182 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 4,373,212 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRRRLRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRRLRLRL/highway`, `LLRLRLLLRRRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRRLRLRL 732 6 -6 4171983
```
<!-- /claim-evidence -->
