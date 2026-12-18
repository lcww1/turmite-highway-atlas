# LLRRRLLRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/793494f8e2775db372cc.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLRLRLLL](../../images/LLRRRLLRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 69,972,080 |
| Position and incoming heading | 69,972,081 |
| Full read/write event | 69,972,081 |
| Least period | 982 |
| Displacement (east, north) | (+5, +5) |

**Previously reported.** Volunteer 7,523 is the whole-word mirror. All three dated maps assign it to highway 529. The atlas archived the physical trace in v1.21.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=7523&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L7524) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.21.0/data/thirteen/certificates.csv#L291)

**Drawing and traversal.** 200 edges per shortest spatial repeat. The v1.21.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-72-thirteen-letter-drawings)

The propagation check holds at move 70,089,037 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLRLRLLL.csv) · [Onset window and numbered turns](../../data/thirteen/evidence.zip) · [Verification](../../METHODS.md#the-72-thirteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLRLRLLL/highway`, `LLRRRLLRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLRLRLLL 982 5 5 69972081
```
<!-- /claim-evidence -->
