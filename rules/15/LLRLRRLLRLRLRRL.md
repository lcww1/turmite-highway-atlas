# LLRLRRLLRLRLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRLRLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/26ae64e898c5fb3c5a76.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLRLRLRRL](../../images/LLRLRRLLRLRLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 8,276 |
| Position and incoming heading | 8,277 |
| Full read/write event | 8,277 |
| Least period | 180 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 19,147 is the whole-word mirror. All three dated maps assign it to highway 1110. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=19147&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L19148) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L556)

**Drawing and traversal.** 34 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 11,700 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLRLRLRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRLRLRRL/highway`, `LLRLRRLLRLRLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRLRLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRLRLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRLRLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRLRLRRL 180 2 2 8277
```
<!-- /claim-evidence -->
