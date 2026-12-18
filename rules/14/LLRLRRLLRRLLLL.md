# LLRLRRLLRRLLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRLRRLLRRLLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/05075a599656ed74c921.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRLRRLLRRLLLL](../../images/LLRLRRLLRRLLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 56,821,688 |
| Position and incoming heading | 56,821,689 |
| Full read/write event | 56,821,971 |
| Least period | 296 |
| Displacement (east, north) | (+2, +2) |

**Previously reported.** Volunteer 15,563 is the whole-word mirror. All three dated maps assign it to highway 956. The atlas archived the physical trace in v1.24.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=15563&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L15564) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.24.0/data/fourteen/certificates.csv#L481)

**Drawing and traversal.** 73 edges per shortest spatial repeat. The v1.24.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-111-fourteen-letter-drawings)

The propagation check holds at move 56,983,848 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRLRRLLRRLLLL.csv) · [Onset window and numbered turns](../../data/fourteen/evidence.zip) · [Verification](../../METHODS.md#the-111-fourteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRLRRLLRRLLLL/highway`, `LLRLRRLLRRLLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRLRRLLRRLLLL` in the evidence tables.

`python3 tools/evidence.py LLRLRRLLRRLLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRLRRLLRRLLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRLRRLLRRLLLL 296 2 2 56821971
```
<!-- /claim-evidence -->
