# LRLRRRLLLRRRLRLR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRLLLRRRLRLR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/8ad4873b7fa0c4a11cd5.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRLLLRRRLRLR](../../images/LRLRRRLLLRRRLRLR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 60,260,164 |
| Position and incoming heading | 60,260,165 |
| Full read/write event | 60,260,197 |
| Least period | 1,672 |
| Displacement (east, north) | (-4, -12) |

**Previously reported.** Volunteer 44,602 is the literal spelling. All three dated maps assign it to highway 2108. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=44602&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L44603) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2151)

**Drawing and traversal.** 352 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 60,354,044 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRLLLRRRLRLR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRLLLRRRLRLR/highway`, `LRLRRRLLLRRRLRLR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRLLLRRRLRLR` in the evidence tables.

`python3 tools/evidence.py LRLRRRLLLRRRLRLR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRLLLRRRLRLR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRLLLRRRLRLR 1672 -4 -12 60260197
```
<!-- /claim-evidence -->
