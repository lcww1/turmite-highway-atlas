# LRLRRRLRRLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLRRLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/94e63f3fb4330cd36fb0.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLRRLLRRRR](../../images/LRLRRRLRRLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 126,147 |
| Position and incoming heading | 126,148 |
| Full read/write event | 126,149 |
| Least period | 198 |
| Displacement (east, north) | (+1, +3) |

**Previously reported.** Volunteer 31,162 is the literal spelling. All three dated maps assign it to highway 1624. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=31162&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L31163) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L642)

**Drawing and traversal.** 52 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 202,950 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLRRLLRRRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLRRLLRRRR/highway`, `LRLRRRLRRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLRRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLRRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLRRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLRRLLRRRR 198 1 3 126149
```
<!-- /claim-evidence -->
