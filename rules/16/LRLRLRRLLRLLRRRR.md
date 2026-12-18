# LRLRLRRLLRLLRRRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRLRRLLRLLRRRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/3a84ea16dadbf6e37a38.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRLRRLLRLLRRRR](../../images/LRLRLRRLLRLLRRRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 24,459,064 |
| Position and incoming heading | 24,459,065 |
| Full read/write event | 24,459,065 |
| Least period | 3,100 |
| Displacement (east, north) | (-4, +16) |

**Previously reported.** Volunteer 62,058 is the literal spelling. All three dated maps assign it to highway 2652. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=62058&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L62059) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L2185)

**Drawing and traversal.** 744 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 24,604,700 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRLRRLLRLLRRRR.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRLRRLLRLLRRRR/highway`, `LRLRLRRLLRLLRRRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRLRRLLRLLRRRR` in the evidence tables.

`python3 tools/evidence.py LRLRLRRLLRLLRRRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRLRRLLRLLRRRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRLRRLLRLLRRRR 3100 -4 16 24459065
```
<!-- /claim-evidence -->
