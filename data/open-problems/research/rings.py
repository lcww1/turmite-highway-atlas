"""Independent finite check of the two-ring argument, using unbounded site coordinates."""
from collections import Counter

DIRECTIONS = [(0, 1), (1, 0), (0, -1), (-1, 0)]


def face(x, y, h):
    return x + int(h in (2, 3)), y + int(h in (1, 2))


def check(ok, t):
    if not ok:
        raise ValueError(f'Failed at move {t}')


def run(steps):
    reads, marks = Counter(), Counter()
    x = y = h = level = high = count = maximum = 0
    print("m,tau_m,tau_next,downcrossings,max_reads_first_four")
    for t in range(1, steps + 1):
        a = face(x, y, h)
        p = x, y
        check(marks[a] % 2 == int(a != (0, 0)), t)
        c = reads[p] % 5
        reads[p] += 1
        switch = c in (2, 3)
        h = (h + (1 if switch else -1)) % 4
        dx, dy = DIRECTIONS[h]
        x, y = x + dx, y + dy
        b = face(x, y, h)
        other = 2*p[0] + 1 - a[0], 2*p[1] + 1 - a[1]
        check(b == (other if switch else a), t)
        now = max(map(abs, b))
        if switch:
            delta = 1 if c == 2 else -1
            marks[a] += delta
            marks[b] += delta
        if now > high:
            if high >= 2:
                check(count >= 4, t)
                print(high, opened, t, count, maximum, sep=',')
            high, opened, count, maximum = now, t, 0, reads[p]
        elif high >= 2:
            if count < 4 and {level, max(map(abs, other))} == {high - 1, high}:
                maximum = max(maximum, reads[p])
                check(maximum <= 7, t)
            if (level, now) == (high - 1, high - 2):
                count += 1
        level = now


if __name__ == '__main__':
    run(1_000_000)
