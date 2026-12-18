# LLRRRLLLLRLLRRL

[Open the plate](https://lcww1.github.io/turmite-highway-atlas/index.html#LLRRRLLLLRLLRRL) · [Drawing and traversals](https://lcww1.github.io/turmite-highway-atlas/shapes/f2defdd95cd384251597.html) · [All lengths](../../catalogue/README.md)

![Twelve periods and one enlarged period of LLRRRLLLLRLLRRL](../../images/LLRRRLLLLRLLRRL.png)

| Quantity | Value |
|---|---:|
| First repeating position | 33,147,891 |
| Position and incoming heading | 33,147,892 |
| Full read/write event | 33,147,892 |
| Least period | 532 |
| Displacement (east, north) | (-2, -2) |

**Previously reported.** Volunteer 19,939 is the whole-word mirror. All three dated maps assign it to highway 1147. The atlas archived the physical trace in v1.27.0. [Volunteer record](https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=19939&fields=1023) · [Dated assignments](../../data/coverage/evidence/assignments.csv#L19940) · [Archived certificate](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/fifteen/certificates.csv#L1043)

**Drawing and traversal.** 52 edges per shortest spatial repeat. The earlier replay of LLRRRLRLLL matches the drawing with a different order. [Comparison source](https://github.com/lcww1/turmite-highway-atlas/blob/v1.27.0/data/ten/certificates.csv#L11) [Evidence and scope](../../SOURCES.md#the-154-fifteen-letter-drawings)

The propagation check holds at move 33,231,380 and again at full onset. No proper divisor preserves the headings. [Physical trace](../../data/traces/LLRRRLLLLRLLRRL.csv) · [Onset window and numbered turns](../../data/fifteen/evidence.zip) · [Verification](../../METHODS.md#the-154-fifteen-letter-drawings)

<!-- claim-evidence -->
## Check the evidence

Find `LLRRRLLLLRLLRRL/highway`, `LLRRRLLLLRLLRRL/least_period` and the three onset claims by [looking up](../../VERIFICATION.md#look-up-a-claim) `LLRRRLLLLRLLRRL` in the evidence tables.

`python3 tools/evidence.py LLRRRLLLLRLLRRL`

[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · [Period trace](../../data/traces/LLRRRLLLLRLLRRL.csv) · [Build instructions](../../VERIFICATION.md#literal-replay)

```sh
./replay LLRRRLLLLRLLRRL 532 -2 -2 33147892
```
<!-- /claim-evidence -->
