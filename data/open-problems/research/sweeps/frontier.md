# OP-06 · One column or an endpoint estimate

[Doublings](epochs.md) · [Lean](Pair.lean) · [Half-plane checker](frontier.cpp) · [Enumeration](frontier.csv)

There are two independent ways to relax the eastward passage test. Neither proves that the required events occur indefinitely on either blank walk.

* **One column suffices.** For arbitrarily large D find an instant t such that x(t) exceeds every x in the previous D moves and x(t+2) exceeds x(t). The first condition only compares with the recent past. There is no condition on the width of a regular strip.
* **Endpoints alone suffice** if 62(x(b)−x(a))−(b−a) is unbounded above for a ≤ b. The previous [formal bound](East.lean) uses 10. The stronger constant 62 uses an external finite enumeration and a paper argument specific to the two words.

Either test gives arbitrarily long gaps in the running maximum radius, zero velocity and no highway.

## Two east steps and an intervening vertical step

For D positive the head enters column x(t) facing east. It takes a vertical step and leaves to the east. If both sites read zero the two turns would agree and it would leave to the west. Thus there is a nonzero read at one of two distinct sites, neither visited in the preceding D moves. The [old-read implication](Windows.lean) proves the result. [Pair.lean](Pair.lean) applies to every valid mixed rule on finite paint, with either choice of first letter. Taking a longer preceding interval supplies any lateness threshold.

For word 1 the last western column X−1 is of particular interest. At the first visit there since release, just two further moves to X would suffice. Even the colour and landing depth are free. It would be enough to have such examples with unbounded waiting times anywhere, without the release conditions.

## The first fifteen entries on a fresh side

For either word rotate a fresh side to x ≥ 0. Allow arbitrary even entry heights at x = 0, facing east. This permits all actual crossings after translating the height origin, by alternating step axes and chessboard parity. Each excursion ends on the first west exit to −1. Stop the whole experiment on first reaching x = 24. Keep all writes on this side between entries.

1. The first twelve entries always return. Maximum depths through successive entries are 0, 0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 9.
2. If depth 24 is reached in at most fourteen entries, a translation with displacement (2,2) and lag 168 or 196 is forced from that landing. Through thirteen entries only 168 occurs. [Both examples](frontier.py) work for both words. These supplied entries need not arise from a blank walk. The examples do show the limit of forced return for arbitrary suppliers.
3. **If depth 24 is reached in at most fifteen entries, at least 365 west steps have already occurred across the 24 cuts entering columns 0 through 23.** There is no claim of translation on entry fifteen.

The [checker](frontier.cpp) uses the [connected component induction](../fresh.md#the-first-25-entries), now truncating a history at depth 24. A component is a connected set of excursions under overlap of departure sites, including sites restored to blank. Components of earlier returned excursions can be replayed separately. Start the last entry at height zero. At each newly queried site either no component covered it or a disjoint earlier component at a parity-correct translation did. In the latter case place it and charge its entry count. This exhausts the possibilities, since all components of the earlier history returned before reaching 24. Store a returned component when all budget was charged. Uncontacted components are irrelevant to the prefix up to 24. Every depth-24 branch is tested even if budget remains.

Write s for the charged count and t for moves since the last entry. That excursion has t/2 horizontal moves and displacement 24. Its west count is t/4−12. Earlier returns give at least s additional west steps out of column zero. The table gives the minima of t and s+t/4−12 on reaching branches. No step crosses back from 24 before the stopping instant. At levels 13, 14, 15 the minima of the latter quantity are 381, 365, 365 for both words.

For the additional assertion at levels 13 and 14, at least twelve prior entries are charged. Any remaining unexposed component can have only one entry, which uses column zero alone. Starting at 24 the checker follows a candidate period entirely in x ≥ 1, verifies the final heading and displacement v, and compares pre-period colour at z with post-period colour at z+v along every forward ray from a departure site, including the departure itself. Beyond the rightmost write both are zero. Induction now repeats the block forever without consulting any missing cell. The lag columns count successful branch checks, with −1 where omitted. They do not count inequivalent highways.

Each row packs 24 five-bit digits in a 128-bit unsigned integer. Zero means unused and the other digits are colour plus one. A hash identifies candidate states only. All row words must agree for merging. Storage, position or duration guard failure invalidates the calculation. The last level needs no stored states.

## Charging whole blocks of cuts

Take B at or east of the starting head and all initial paint. Suppose x(t)=B+r with r ≥ 1. Begin with the cut into column B+1 and work east while at least 24 further columns are available beyond the current cut. Write k for the current target column. Consider the prefix up to first reaching k+24.

* If there are at least fifteen west returns across this cut, count fifteen and advance by one cut.
* Otherwise at most fifteen entries have occurred, including the ongoing excursion. The half-plane result gives at least 365 west steps across cuts k through k+23. Count 360 and advance by 24 cuts.

The cuts counted in different steps are disjoint. At most 24 remain. Thus there are at least 15(r−24) west steps. Net horizontal gain is at least r and the axes alternate, so

    t ≥ 2(r + 30(r−24)) − 1 = 62r − 1441.

Consequently 62x(t)−t has a global upper bound. On a highway, shift both interval endpoints back by whole periods until the earlier is below onset plus period. The expression using their differences is unchanged, hence bounded by the global estimate and a finite prefix. This proves the endpoint test by [record-gap equivalence](RecordGaps.lean). Rotation gives the same period factor 62 for the largest absolute displacement component.

## Even a short penetration can refute bounded memory

For example suppose that after arbitrarily long intervals strictly west of a cut the head enters and reaches depth ten in at most twelve entries, allowing any time outside between entries. If all nonzero reads had bounded age eventually, take a sufficiently late interval longer than that bound. On the first departure from each site on the far side since the interval, its old colour must be zero. Therefore the supplied excursions agree with the blank half-plane calculation until depth ten, a contradiction. Likewise depth 24 in at most fifteen entries with fewer than 365 west steps on the indicated cuts suffices. These arguments require neither a globally fresh cut nor a clock bound on the approach.

## Observations and reproduction

The [instrumented western calculation](pairs.py) checks the first five [doublings](epochs.md), 23,808 approaches starting at north records 767 through 24,574. Every first visit to X−1 since release was followed by a landing at X two moves later. The smallest waiting time from release at scale 6,144 was 12,399. The whole western time was below 62W in all cases, while 546 approaches took at least 10W for W columns. The [table](pairs.txt) gives scale, approaches, minimum wait and the count taking at least 10W. The cut was chosen using the earlier moving-edge analysis. Finite checks do not imply unbounded waits on the blank walk.

Use a writable copy with a C++17 compiler supporting unsigned 128-bit integers. Allow roughly 0.6 GiB for the enumeration and run the checks sequentially.

```sh
set -e
c++ -std=c++17 -O3 -Wall -Wextra frontier.cpp -o frontier
./frontier > actual.csv
diff -u frontier.csv actual.csv
python3 -B frontier.py > actual.txt
diff -u frontier.txt actual.txt
python3 -B pairs.py > pairs.cpp
c++ -std=c++17 -O3 -Wall -Wextra pairs.cpp -o pairs
for p in 384 768 1536 3072 6144; do ./pairs "$p" < dyad.in; done > observed.txt
diff -u pairs.txt observed.txt
```

For the [kernel replay](pair.txt) use the [staged project](README.md#reproduction) with Windows and East built.

```sh
lean -j1 -s65536 -o Pair.olean Pair.lean
leanchecker --verbose Pair
```
