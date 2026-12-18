# LRLRRRLRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3f2811f6224900490b39.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRLLLRRRR](../../images/LRLRRRLRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 4,630,206 |
| Position and incoming heading | 4,630,207 |
| Full read/write event | 4,630,208 |
| Least period | 246 |
| Displacement (east, north) | (-1, -3) |

**Previously reported.** Volunteer 30,906 is the literal spelling. All three dated maps assign it to highway 1613. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30906&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30907) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L828)

**Drawing and traversal.** 53 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 4,786,422 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRLLLRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRLLLRRRR/highway`, `LRLRRRLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRLLLRRRR 246 -1 -3 4630208
```
<!-- /claim-evidence -->
