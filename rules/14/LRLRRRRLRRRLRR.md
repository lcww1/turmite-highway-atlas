# LRLRRRRLRRRLRR

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLRRRLRR) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/0a028d9177265f06911d.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLRRRLRR](../../images/LRLRRRRLRRRLRR.png)

| Quantity | Value |
|---|---:|
| First repeating position | 558,355 |
| Position and incoming heading | 558,356 |
| Full read/write event | 558,373 |
| Least period | 776 |
| Displacement (east, north) | (+6, +6) |

**Previously reported.** Volunteer 14,202 is the literal spelling. All three dated maps assign it to highway 874. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=14202&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L14203) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L571)

**Drawing and traversal.** 172 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 662,962 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLRRRLRR.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLRRRLRR/highway`, `LRLRRRRLRRRLRR/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLRRRLRR` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLRRRLRR`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLRRRLRR.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLRRRLRR 776 6 6 558373
```
<!-- /claim-evidence -->
