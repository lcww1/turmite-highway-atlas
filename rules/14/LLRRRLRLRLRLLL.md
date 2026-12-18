# LLRRRLRLRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLRLRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3fecb26993e9249967dc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLRLRLRLLL](../../images/LLRRRLRLRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,556 |
| Position and incoming heading | 1,557 |
| Full read/write event | 1,557 |
| Least period | 726 |
| Displacement (east, north) | (+7, -7) |

**Previously reported.** Volunteer 15,011 is the whole-word mirror. All three dated maps assign it to highway 917. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15011&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15012) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L564)

**Drawing and traversal.** 145 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 3,630 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLRLRLRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLRLRLRLLL/highway`, `LLRRRLRLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLRLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLRLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLRLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLRLRLRLLL 726 7 -7 1557
```
<!-- /claim-evidence -->
