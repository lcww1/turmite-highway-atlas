# LLRLRRLRLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLRLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/63d438dc045d2cb84674.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLRLRRRR](../../images/LLRLRRLRLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 97,344,325 |
| Position and incoming heading | 97,344,326 |
| Full read/write event | 97,344,327 |
| Least period | 552 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 7,860 is the literal spelling. All three dated maps assign it to highway 18791. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7860&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7861) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L274)

**Drawing and traversal.** 145 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 97,788,456 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLRLRRRR.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLRLRRRR/highway`, `LLRLRRLRLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLRLRRRR` in the evidence tables.

`python3 tools/evidence.py LLRLRRLRLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLRLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLRLRRRR 552 2 -2 97344327
```
<!-- /claim-evidence -->
