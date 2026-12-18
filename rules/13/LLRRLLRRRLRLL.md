# LLRRLLRRRLRLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRRLRLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/78ebe56e222e9bd57e92.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLLRRRLRLL](../../images/LLRRLLRRRLRLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 3,778,751 |
| Position and incoming heading | 3,778,752 |
| Full read/write event | 3,778,752 |
| Least period | 386 |
| Displacement (east, north) | (+3, -3) |

**Previously reported.** Volunteer 6,707 is the whole-word mirror. All three dated maps assign it to highway 476. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=6707&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L6708) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L261)

**Drawing and traversal.** 80 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 3,821,267 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLLRRRLRLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRRLRLL/highway`, `LLRRLLRRRLRLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRRLRLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRRLRLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRRLRLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRRLRLL 386 3 -3 3778752
```
<!-- /claim-evidence -->
