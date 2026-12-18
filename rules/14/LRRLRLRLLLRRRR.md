# LRRLRLRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRRLRLRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/39f77ce6b388c703647c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRRLRLRLLLRRRR](../../images/LRRLRLRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 90,061,245 |
| Position and incoming heading | 90,061,246 |
| Full read/write event | 90,061,246 |
| Least period | 196 |
| Displacement (east, north) | (+2, -2) |

**Previously reported.** Volunteer 15,446 is the literal spelling. All three dated maps assign it to highway 959. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15446&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15447) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L344)

**Drawing and traversal.** 44 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 90,116,292 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRRLRLRLLLRRRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRRLRLRLLLRRRR/highway`, `LRRLRLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRRLRLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRRLRLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRRLRLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRRLRLRLLLRRRR 196 2 -2 90061246
```
<!-- /claim-evidence -->
