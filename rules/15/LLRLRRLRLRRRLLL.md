# LLRLRRLRLRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f5f97c1243070c87553c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLRRRLLL](../../images/LLRLRRLRLRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 9,077,825 |
| Position and incoming heading | 9,077,826 |
| Full read/write event | 9,077,842 |
| Least period | 490 |
| Displacement (east, north) | (+5, -5) |

**Previously reported.** Volunteer 29,003 is the whole-word mirror. All three dated maps assign it to highway 1529. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=29003&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L29004) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1032)

**Drawing and traversal.** 111 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 9,082,346 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLRRRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRRLLL/highway`, `LLRLRRLRLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRRLLL 490 5 -5 9077842
```
<!-- /claim-evidence -->
