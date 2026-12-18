# LRLRLRLRLLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRLRLLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/a3cf496f65f9692d2165.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRLRLLLRRRR](../../images/LRLRLRLRLLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 57,529,010 |
| Position and incoming heading | 57,529,011 |
| Full read/write event | 57,529,013 |
| Least period | 574 |
| Displacement (east, north) | (-5, +3) |

**Previously reported.** Volunteer 30,890 is the literal spelling. All three dated maps assign it to highway 1618. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30890&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30891) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1056)

**Drawing and traversal.** 143 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 57,661,302 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRLRLLLRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRLRLLLRRRR/highway`, `LRLRLRLRLLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRLRLLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRLRLLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRLRLLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRLRLLLRRRR 574 -5 3 57529013
```
<!-- /claim-evidence -->
