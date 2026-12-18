# LLLRLLRRLRLLLLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRLLRRLRLLLLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5850dc440562696d3062.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRLLRRLRLLLLRL](../../images/LLLRLLRRLRLLLLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 16,374,985 |
| Position and incoming heading | 16,374,986 |
| Full read/write event | 16,374,986 |
| Least period | 512 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 48,439 is the whole-word mirror. All three dated maps assign it to highway 12909. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=48439&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L48440) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1957)

**Drawing and traversal.** 114 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 16,777,728 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRLLRRLRLLLLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRLLRRLRLLLLRL/highway`, `LLLRLLRRLRLLLLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRLLRRLRLLLLRL` in the evidence tables.

`python3 tools/evidence.py LLLRLLRRLRLLLLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRLLRRLRLLLLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRLLRRLRLLLLRL 512 2 -2 16374986
```
<!-- /claim-evidence -->
