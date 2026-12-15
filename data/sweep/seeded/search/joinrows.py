from splice import X, graph

PREFIX = "LLRLRRLLL"


def joins(low, high):
    if len(low) + len(high) > 36:
        return
    seen = []

    def rec(i, j, x, h, D):
        if i == len(low):
            if j != len(high):
                return
            for parity in (0, 1):
                line = [
                    (a, u, "R" if (g - r) % 4 == 1 else "L")
                    for u, (a, r, g) in enumerate(seen)
                    if a % 2 == parity
                ]
                if len(line) > 9 or not PREFIX.startswith(
                    "".join(c for a, u, c in sorted(line))
                ):
                    return
            yield high, D, tuple(seen)
            return
        a, g = low[i + 1]
        if x == a and (h - g) % 2 == 1:
            seen.append((x, h, g))
            u, v = low[i + 2] if i + 2 < len(low) else (0, 0)
            yield from rec(i + 2, j, u + X[v], v, D)
            seen.pop()
        if j < len(high):
            a, g = high[j]
            d = D if j else x
            if x == a + d and (h - g) % 2 == 1:
                seen.append((x, h, g))
                u, v = high[j + 1]
                yield from rec(i, j + 2, d + u + X[v], v, d)
                seen.pop()

    u, h = low[0]
    yield from rec(0, 0, u + X[h], h, None)
