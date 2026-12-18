# LLLRRRLLRRRLRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRLLRRRLRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f69f96bcfdca59935c71.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRLLRRRLRRR](../../images/LLLRRRLLRRRLRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,241,444 |
| Position and incoming heading | 1,241,445 |
| Full read/write event | 1,241,445 |
| Least period | 7,216 |
| Displacement (east, north) | (-14, +14) |

**Previously reported.** Volunteer 30,520 is the literal spelling. All three dated maps assign it to highway 1593. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=30520&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L30521) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1163)

**Drawing and traversal.** 1,050 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 1,854,512 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRLLRRRLRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRLLRRRLRRR/highway`, `LLLRRRLLRRRLRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRLLRRRLRRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRLLRRRLRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRLLRRRLRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRLLRRRLRRR 7216 -14 14 1241445
```
<!-- /claim-evidence -->
