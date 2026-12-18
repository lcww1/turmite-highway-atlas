# LLLRRRLLRRRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/368878ebfd49076f02b4.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRRRLLL](../../images/LLLRRRLLRRRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 20,981,927 |
| Position and incoming heading | 20,981,928 |
| Full read/write event | 20,981,928 |
| Least period | 1,172 |
| Displacement (east, north) | (+6, -6) |

**Previously reported.** Volunteer 14,535 is the whole-word mirror. All three dated maps assign it to highway 897. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14535&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14536) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L588)

**Drawing and traversal.** 219 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 21,003,378 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRRRLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRRLLL/highway`, `LLLRRRLLRRRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRRLLL` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRRLLL 1172 6 -6 20981928
```
<!-- /claim-evidence -->
