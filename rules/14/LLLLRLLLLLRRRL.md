# LLLLRLLLLLRRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLLLRLLLLLRRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/c7e94e5193bf52c87f98.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLLLRLLLLLRRRL](../../images/LLLLRLLLLLRRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 794,418 |
| Position and incoming heading | 794,419 |
| Full read/write event | 794,420 |
| Least period | 444 |
| Displacement (east, north) | (-2, +2) |

**Previously reported.** Volunteer 9,199 is the whole-word mirror. All three dated maps assign it to highway 613. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=9199&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L9200) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L531)

**Drawing and traversal.** 77 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 909,756 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLLLRLLLLLRRRL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLLLRLLLLLRRRL/highway`, `LLLLRLLLLLRRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLLLRLLLLLRRRL` in the evidence tables.

`python3 tools/evidence.py LLLLRLLLLLRRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLLLRLLLLLRRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLLLRLLLLLRRRL 444 -2 2 794420
```
<!-- /claim-evidence -->
