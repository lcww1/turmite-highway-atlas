# LLRLRRLRLLLRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0d7cf82d649bb1cbc863.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLRRLRL](../../images/LLRLRRLRLLLRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 13,172,830 |
| Position and incoming heading | 13,172,831 |
| Full read/write event | 13,172,831 |
| Least period | 1,704 |
| Displacement (east, north) | (-6, -6) |

**Previously reported.** Volunteer 42,827 is the whole-word mirror. All three dated maps assign it to highway 2053. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=42827&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L42828) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2155)

**Drawing and traversal.** 153 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 13,670,056 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLRRLRL/highway`, `LLRLRRLRLLLRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLRRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLRRLRL 1704 -6 -6 13172831
```
<!-- /claim-evidence -->
