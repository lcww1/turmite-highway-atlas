# LRLRRRRLLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LRLRRRRLLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/6053ad5277c77709bb7c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LRLRRRRLLLRRRL](../../images/LRLRRRRLLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 5,334,031 |
| Position and incoming heading | 5,334,032 |
| Full read/write event | 5,334,034 |
| Least period | 180 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 9,093 is the whole-word mirror. All three dated maps assign it to highway 606. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9093&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9094) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L296)

**Drawing and traversal.** 42 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 5,345,460 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LRLRRRRLLLRRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LRLRRRRLLLRRRL/highway`, `LRLRRRRLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LRLRRRRLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LRLRRRRLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LRLRRRRLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LRLRRRRLLLRRRL 180 -2 -2 5334034
```
<!-- /claim-evidence -->
