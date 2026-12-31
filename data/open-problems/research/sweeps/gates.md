# A boundary test three rows down

Use the [sweep convention](README.md) with word 2 rotated 180 degrees. The following is a local paper argument. A gate is a column where a north step from row n−3 can enter row n−2. The walk has a fixed arrival axis at each cell by chessboard parity, so gates have the same parity as L and R.

**Conditional reduction.** Begin with a sweep on row n having the third-row pattern below. Count contacts up to the next north record or first failure. Assume the two wall caps below. Assume that on row n−2 the gates L through R−4 receive at most two north inputs each, and R−2 receives none. Then the excursion stays in [L−1,R+1] and cannot touch the strict interiors of rows n−1 and n. A second north input at R forces the next sweep and restores the same third-row pattern. If the excursion never makes that input, the head must tend to minus infinity in y. In particular any finite lower bound for this single excursion suffices for the return.

## Formation of the third row

Let W = R−L be even and at least four. The following row from x = L−1 through R+1 at y = n−2 suffices, measured immediately after the west landing.

```text
A CF E^(W−4) FDBA
```

Here CF is a pair of colours, and the exponent counts copies of E. To see why this pattern arises, consider the previous sweep on row n−1 with bounds L+1 and R−1. Require the previous return lemma's width and interior conditions.

* Each old piece anchored at x leaves the pair x,x−1 on row n−2 as D,D for S and E,E for T. The incoming D at x comes from the preceding piece or the entry. The new T above S turns D,D into E,E. The new S above T leaves E,E unchanged. These pairs fill exactly L+2 through R−3.
* The previous entry left C at R−1 and F at R−2 on row n−2. The right pair at R−1,R is first reached at R from below, since the horizontal neighbour at R−2 is protected and R+1 lies outside the previous width. The four reads ACCA force the north record and leave D,B there.
* The first seven reads after the previous west landing leave C,F at L,L+1 on row n−2. Any further contact with this pair must first enter L from below, because the interior L+2 is protected and the upper left corner cannot be revisited. Such an input reads CF and goes south, leaving D,G. A further input would turn west on D and violate the previous width bound. The last appended S does not touch this pair.
* The outside cells are fresh. Thus CF or DG exhausts the left alternatives. The DG case necessarily fails the next strict-interior test. After the seven forced west-corner reads a southward arrival at L turns east on D and then north on G into (L+1,n−1). Two successive clean returns exclude this alternative.

## Gate responses

After the west landing on row n, the seven forced reads end at (L,n−2) heading south. With CF present, CA sends the head south from L−1. Thereafter each north input to the third row has a local response.

| Gate | First input | Second input |
|---|---|---|
| L | DB, exit south from L−1 | EF, exit south from L+1 |
| L+2, L+4, …, R−4 | EE, exit south from the next column east | FF, same exit |
| R−2 | excluded | excluded |
| R | BD, exit south from R−1 | CAACCA, land facing north at (R+1,n+1) |

Each pair of responses is read in chronological order at its own gate. Different gates use disjoint cells, so any interleaving of these responses is safe. The two interior rows at the top remain protected. The second input at R gives the requisite corner changes and the next sweep by the piece table. The seven forced reads at the left were the only contact there on rows n and n−1. Hence the next third row has CF, preserving the induction condition.

The caps are sufficient and can be relaxed. Each interior gate starts on E. Its first two inputs send east, then three send west. At a horizontal cell receiving these outputs, a south exit requires an R on arrival from the west or an L on arrival from the east. Thus its successive letters prescribe the allowed order of the two adjacent gates' outputs. For instance, if the gate two columns farther west has already fired twice on EE and FF, its horizontal neighbour is on G and can accept three consecutive arrivals from the east on G,H,I.

## Wall caps imply the width bound

The exterior columns L−1 and R+1 were virgin immediately before the west landing. Count horizontal arrivals on these two columns, including that landing. Require at most two arrivals per site with one optional exception. Allow a third westward arrival at (L−1,n−4) only after the site (L−1,n−2) has already had two westward arrivals.

On the left wall horizontal arrivals are westward up to the first failure, on rows n,n−2,n−4 and so on. The first two visits to a gate use A then B. Both turn south and the partner one row lower uses A then B, both sending the head back east. These pairs are disjoint. On the right wall the corresponding responses are north and west, with a north step from row n opening the next record. The exception on the left turns north on C, finding the partner on row n−3 already at C from the two higher contacts. That C sends the head east. The cap prevents the higher gate from needing this partner again.

This proof and the third-row argument can be applied to the first possible failure. In the shared corners the two descriptions trace the same physical moves. The upper test fixes all contacts on the walls from row n−2 upward, and the wall test prevents any outward exit farther down. A first failure must therefore involve an excess input, an input at the excluded gate or failure of the initial pattern.

## Why a nonreturn would escape south

Consider any finite segment in the strip up to row n. Count departures M(z) at each site z. At vertical-arrival sites each right turn either arrives from the north or leaves to the east. At horizontal-arrival sites each left turn either arrives from the east or leaves to the north. At a fixed z these moves charge distinct visits to its northern and eastern neighbours, allowing for the two segment endpoints.

Let f(z) be the number of R letters at a vertical-arrival site, or the number of L letters at a horizontal-arrival site. Each block of 21 reads there contains f(z) charged moves. Therefore

```text
f(z) floor(M(z)/21) ≤ M(z+north) + M(z+east) + 2.
```

Both f values are positive. Set B to zero outside the strip or above row n. In order from the top down and from east to west define

```text
B(z) = 21 floor((B(z+north) + B(z+east) + 2) / f(z)) + 20.
```

Induction gives M(z) ≤ B(z) uniformly over segment duration. Hence every finite upper slab must eventually be vacated permanently by a nonreturning walk in the strip. This argument does not assume any behaviour of the field below that slab. It leaves open whether width, the gate caps and avoidance of permanent south escape hold indefinitely from the two blank starts.

## A fourth count forces the return itself

Pick a virgin row b below the previous global minimum y, also below n−5. Count south arrivals there. Require all these gates to lie in [L,R) with at most two arrivals per gate. One optional exception is a third arrival at L+19 after two arrivals at L+17. A gate is necessarily a vertical-arrival cell. At its first two arrivals A and B send the head east and the partner's A and B turn north. These pairs are disjoint by parity. At the exceptional third arrival, C sends the head west, finding the partner at L+18 already on C, hence turning north. No southward exit is possible. At the first possible failure no horizontal arrival can originate on the floor except from one of these gates. The allowed gate range keeps the gate pairs strictly inside the wall columns.

Under all four counts, failure of a north record would trap the walk in a finite rectangle, contrary to the visit bound. Thus each such excursion necessarily returns, preserving the sweep and third-row conditions for induction. These counts suffice without a separate assumption about the duration, depth or direction of escape. Establishing the counts for every excursion of the two blank walks remains open.

## Checks

Run `python3 -B cap.py` to check the row formation, both corner variants and the full list of responses on all 2,047 piece words of length zero through ten. This local calculation is independent of the field below the gates. For a separate blank replay run

```sh
c++ -std=c++17 -O3 -Wall -Wextra fourwalls.cpp -o gates
./gates
```

At every n from 400 through 5,000 the expected third row occurred. In chronological order the north inputs were **L,R,R when n plus the word number was odd and R,R otherwise**. No intermediate gate fired. The floor and wall caps held, with the third westward arrival exactly for word 1 at even n. The optional third south input occurred on 2,301 trips for word 2. These are columns in the normalised frame. The two endpoint clocks are the first arrivals on row 5,001.

```text
1 rows 400..5000 LRR 2301 RR 2300 west triples 2301 south triples 0 final clock 251909966
2 rows 400..5000 LRR 2300 RR 2301 west triples 0 south triples 2301 final clock 495084298
```

## Why the lower field matters

The sweep and its third row cannot by themselves force preservation for arbitrary prepared fields. Keep the three rows and virgin exterior unchanged. Put A at (L,n−3) and C at (L+1,n−3). Neither site is read during the top sweep or its first seven corner moves. From (L,n−2) heading south, the next 14 reads are `CAAADBBBEFCCFG` for either word. This lands at (L+1,n−1) heading north, violating the strict-interior condition. The check is in [cap.py](cap.py). This example makes no claim of reachability from blank.
