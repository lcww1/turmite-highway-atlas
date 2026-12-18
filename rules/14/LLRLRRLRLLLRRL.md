# LLRLRRLRLLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1ced0579acc0c89c49fc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLLLRRL](../../images/LLRLRRLRLLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,395,175 |
| Position and incoming heading | 1,395,176 |
| Full read/write event | 1,395,176 |
| Least period | 1,300 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 10,059 is the whole-word mirror. All three dated maps assign it to highway 665. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10059&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10060) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L600)

**Drawing and traversal.** 113 edges per shortest spatial repeat. The earlier replay of LLRLRRLRLR matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/ten/certificates.csv#L9) [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 1,554,366 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLLLRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLLLRRL/highway`, `LLRLRRLRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLLLRRL 1300 6 6 1395176
```
<!-- /claim-evidence -->
