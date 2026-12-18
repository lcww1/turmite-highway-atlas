# LRLRRRRLLLRRRLRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLLLRRRLRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/1e0c38e15a7305802f3b.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLLLRRRLRL](../../images/LRLRRRRLLLRRRLRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 1,147,151 |
| Position and incoming heading | 1,147,152 |
| Full read/write event | 1,147,165 |
| Least period | 316 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 41,861 is the whole-word mirror. All three dated maps assign it to highway 2020. The atlas archived the physical trace in v1.30.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=41861&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L41862) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.30.0/data/sixteen/certificates.csv#L1742)

**Drawing and traversal.** 59 edges per shortest spatial repeat. The v1.30.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-224-sixteen-letter-drawings)

The propagation check holds at move 1,294,652 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLLLRRRLRL.csv) · [Onset window and numbered turns](../../data/sixteen/evidence.zip) · [Verification](../../METHODS.md#the-224-sixteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLLLRRRLRL/highway`, `LRLRRRRLLLRRRLRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLLLRRRLRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLLLRRRLRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLLLRRRLRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLLLRRRLRL 316 -2 2 1147165
```
<!-- /claim-evidence -->
