# LLRRLLRRRRLRLLL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRLLRRRRLRLLL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/e52427fd4f26ad41605c.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRLLRRRRLRLLL](../../images/LLRRLLRRRRLRLLL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 18,089,704 |
| Position and incoming heading | 18,089,705 |
| Full read/write event | 18,089,915 |
| Least period | 552 |
| Displacement (east, north) | (+0, -4) |

**Previously reported.** Volunteer 29,747 is the whole-word mirror. All three dated maps assign it to highway 1559. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=29747&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L29748) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1049)

**Drawing and traversal.** 48 edges per shortest spatial repeat. The v1.27.0 replay establishes this drawing and order. The comparison set supplied no separate earlier cycle for this drawing. Historical priority remains open. [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 18,371,112 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRLLRRRRLRLLL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRLLRRRRLRLLL/highway`, `LLRRLLRRRRLRLLL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRLLRRRRLRLLL` in the evidence tables.

`python3 tools/evidence.py LLRRLLRRRRLRLLL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRLLRRRRLRLLL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRLLRRRRLRLLL 552 0 -4 18089915
```
<!-- /claim-evidence -->
