"""Check complete physical LLRRL tapes and support connectivity at two fresh cuts."""

def prefix(n):
    rows = [(0, "00"), (0, "11"), (-2, "00")]
    for j in range(1, n+1):
        rows.extend([(2*j, "00"), (2*j, "11")])
    return rows


def rise(n, end):
    return [(0, "21003200"+"2200"*n+end), (-2, "121143"),
            (0, "0311"+"3311"*(n-1)+"34"), (0, "14")]


def first(n):
    return prefix(n) + rise(n, "03") + [
        (0, "2420003200"+"2200"*n+"13"+"4433"*(n-1)+"403331")]


def second(n):
    return prefix(n) + [(2*n+2, "00")] + rise(n, "13") + [
        (2*n, "40"), (2*n+2, "211131"),
        (0, "2420003200"+"2200"*(n+1)+"0342"),
        (0, "304311"+"3311"*n+"3403"),
        (-2, "200131"), (-2, "420443"), (-2, "04"), (-2, "10"),
        (-2, "2112111331"),
        (-2, "422420003200"+"2200"*(n+1)+"13"+"4433"*n+"40333103")]


def joined(n):
    return first(n) + [(y+2*n+6, tape) for y, tape in second(2*n)] + [
        (2*n+2, "1221013003")]


def require(b, msg):
    if not b:
        raise ValueError(msg)


def check(rows, expected):
    board, owner = {}, {}
    neighbours = [set() for _ in rows]
    count = [len(rows), 0, 0, 0]
    moves = 0
    for i, (y, tape) in enumerate(rows):
        require(y % 2 == 0, y)
        x = dy = 0
        dx = 1
        for digit in tape:
            require(0 <= x <= 3, (i, x, y))
            before = board.get((x,y), 0)
            require(int(digit) == before, (i, x, y, digit, before))
            j = owner.setdefault((x,y), i)
            neighbours[i].add(j)
            neighbours[j].add(i)
            board[x,y] = (before+1) % 5
            if before in (2,3):
                dx,dy = dy,-dx
            else:
                dx,dy = -dy,dx
            x, y = x+dx, y+dy
            moves += 1
            if dx == 1:
                count[x] += 1
        require(x == -1, i)
    seen, queue = {0}, [0]
    while queue:
        for j in neighbours[queue.pop()]:
            if j not in seen:
                queue.append(j)
                seen.add(j)
    require(len(seen) == len(rows), ("disconnected", len(rows)))
    require((*count, moves) == expected, (count, moves, expected))


for n in list(range(1,101)) + [1000]:
    check(first(n), (2*n+8, 3*n+4, n+2, 0, 20*n+40))
    check(second(n), (2*n+18, 2*n+10, 3*n+7, n+3, 28*n+116))
    check(joined(n), (6*n+27, 7*n+15, 7*n+10, 2*n+3, 76*n+166))
print("303 connected histories checked")
