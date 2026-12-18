# LLLRRRRRLLRLLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLRRRRRLLRLLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/72669cda69e87f25f400.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLRRRRRLLRLLRR](../../images/LLLRRRRRLLRLLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 10,967 |
| Position and incoming heading | 10,968 |
| Full read/write event | 10,968 |
| Least period | 1,670 |
| Displacement (east, north) | (+7, +7) |

**Previously reported.** Volunteer 25,848 is the literal spelling. All three dated maps assign it to highway 1390. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=25848&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L25849) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1141)

**Drawing and traversal.** 197 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 15,030 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLRRRRRLLRLLRR.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLRRRRRLLRLLRR/highway`, `LLLRRRRRLLRLLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLRRRRRLLRLLRR` in the evidence tables.

`python3 tools/evidence.py LLLRRRRRLLRLLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLRRRRRLLRLLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLRRRRRLLRLLRR 1670 7 7 10968
```
<!-- /claim-evidence -->
