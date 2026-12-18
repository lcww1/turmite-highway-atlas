# LLLRRLRLLLLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRLRLLLLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/26aef6e70faa62d70576.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRLRLLLLLLLRL](../../images/LLLRRLRLLLLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 222,488 |
| Position and incoming heading | 222,489 |
| Full read/write event | 222,489 |
| Least period | 1,324 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 49,063 is the whole-word mirror. All three dated maps assign it to highway 2245. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=49063&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L49064) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2133)

**Drawing and traversal.** 84 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 340,268 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRLRLLLLLLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRLRLLLLLLLRL/highway`, `LLLRRLRLLLLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRLRLLLLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRRLRLLLLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRLRLLLLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRLRLLLLLLLRL 1324 -6 -6 222489
```
<!-- /claim-evidence -->
