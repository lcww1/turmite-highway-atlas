# LLRLRLRRLLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLRRLLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/bd976816bc54c94f018f.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLRRLLLRRL](../../images/LLRLRLRRLLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,300,254 |
| Position and incoming heading | 1,300,255 |
| Full read/write event | 1,300,312 |
| Least period | 356 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 10,027 is the whole-word mirror. All three dated maps assign it to highway 599. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=10027&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L10028) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L506)

**Drawing and traversal.** 110 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 1,458,532 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLRRLLLRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLRRLLLRRL/highway`, `LLRLRLRRLLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLRRLLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRLRLRRLLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLRRLLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLRRLLLRRL 356 2 2 1300312
```
<!-- /claim-evidence -->
