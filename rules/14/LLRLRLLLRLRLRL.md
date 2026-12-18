# LLRLRLLLRLRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRLRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/5eb039bd7070ecfc6b8f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRLRLRL](../../images/LLRLRLLLRLRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 8,456,062 |
| Position and incoming heading | 8,456,063 |
| Full read/write event | 8,456,063 |
| Least period | 292 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 10,987 is the whole-word mirror. All three dated maps assign it to highway 711. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10987&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10988) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L471)

**Drawing and traversal.** 76 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 8,671,524 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRLRLRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRLRLRL/highway`, `LLRLRLLLRLRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRLRLRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRLRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRLRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRLRLRL 292 2 -2 8456063
```
<!-- /claim-evidence -->
