# LLRLRLLLRRRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRLLLRRRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/dccf19b9a3addaf9ab36.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRLLLRRRLRLLL](../../images/LLRLRLLLRRRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,809,136 |
| Position and incoming heading | 3,809,137 |
| Full read/write event | 3,809,596 |
| Least period | 916 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 59,627 is the whole-word mirror. All three dated maps assign it to highway 2573. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=59627&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L59628) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2075)

**Drawing and traversal.** 222 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 3,909,179 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRLLLRRRLRLLL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRLLLRRRLRLLL/highway`, `LLRLRLLLRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRLLLRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRLLLRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRLLLRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRLLLRRRLRLLL 916 6 -6 3809596
```
<!-- /claim-evidence -->
