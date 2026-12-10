"""Recreate the long-traversal comparison figure from the two physical period traces."""
import argparse
import csv
from collections import Counter
from pathlib import Path

from shape_geometry import edge_pattern, shape_word, vertices
from verify_shapes import common_strip_match, literal_transforms

ROOT = Path(__file__).resolve().parents[1]
LONG = "LLRLLLLRLLRRRRLL"
VOLUNTEER = "LLRLLLLRLLRRRRLLLLRLLLLRLLRRR"


def turns(word, trace):
    with trace.open() as f:
        return "".join(word[int(row["read"])] for row in csv.DictReader(f))


def edge_counts(s, key):
    """Align multiplicities to the same canonical diagonal repeat used by edge_pattern."""
    a, b, support = key
    assert a == b == 68
    expected = set(support)
    anchor = min(expected)
    for path in literal_transforms(vertices(s)):
        if path[-1] not in ((a, b), (-a, -b)):
            continue
        counts = Counter()
        for left, right in zip(path, path[1:]):
            x, y = min(left, right)
            counts[y-x, y % a, left[1] == right[1]] += 1
        low = min(u for u, _, _ in counts)
        shifts = sorted({(anchor[1]-v) % a for u, v, h in counts if u-low == anchor[0] and h == anchor[2]})
        for shift in shifts:
            aligned = {(u-low, (v+shift) % a, h): n for (u, v, h), n in counts.items()}
            if aligned.keys() == expected:
                return aligned
    raise ValueError("No exact alignment for the physical path")


def comparison():
    first = turns(LONG, ROOT / "data/traces" / (LONG+".csv"))
    other = turns(VOLUNTEER, ROOT / "data/shape-review/volunteer-478428292-period.csv")
    key = edge_pattern(first)
    assert key == edge_pattern(other) and common_strip_match(first, other)
    assert shape_word(first) != shape_word(other)
    counts = [edge_counts(s, key) for s in (first, other)]
    assert [sum(c.values()) for c in counts] == [35592, 35156]
    assert len(key[2]) == 6605
    return counts


def render(counts, output):
    from PIL import Image, ImageDraw, ImageFont
    scale = 2
    image = Image.new("RGB", (1200*scale, 560*scale), "#f8f6ef")
    pen = ImageDraw.Draw(image)
    ink = "#183236"
    dim = "#536963"
    colors = ["#9fb6ac", "#4f9394", "#255c67", "#b94422"]
    def text(x, y, msg, size, color=ink):
        pen.text((x*scale,y*scale),msg,font=ImageFont.load_default(size=size*scale),fill=color)
    def line(a, b, color, width):
        pen.line(tuple(round(t*scale) for t in (*a,*b)),fill=color,width=max(1,round(width*scale)))
    for panel, values in enumerate([*counts, {k: counts[0][k]-counts[1][k] for k in counts[0]}]):
        left = panel*400
        text(left+28,17,["35,592 moves per period", "35,156 moves per period", "Where visits differ"][panel],24)
        text(left+29,57,[LONG, "Volunteer rule 478,428,292", "495 of 6,605 edges per repeat"][panel],18,dim)
        segments = []
        for (u,v,h), n in values.items():
            for k in range(2):
                y = 68*k+v
                x = y-u
                segments.append((x,y,x+int(h),y+int(not h),n))
        xmin = min(x for x,_,_,_,_ in segments)
        xmax = max(xx for _,_,xx,_,_ in segments)
        ymin = min(y for _,y,_,_,_ in segments)
        ymax = max(yy for _,_,_,yy,_ in segments)
        step = min(359/(xmax-xmin),312/(ymax-ymin))
        def point(x,y):
            return (left+200+(x-(xmin+xmax)/2)*step,250-(y-(ymin+ymax)/2)*step)
        for x,y,xx,yy,n in sorted(segments,key=lambda s:abs(s[-1])):
            bucket = 0 if n == 1 else 1 if n < 4 else 2 if n < 8 else 3
            color = colors[bucket]
            if panel == 2:
                color = "#bcc8bf" if n == 0 else ("#ae3d1f" if n > 0 else "#176895")
            line(point(x,y),point(xx,yy),color,min(1.6,step*.78))
    for border in (400,800):
        line((border,22),(border,409),"#c9d0c7",1)
    line((28,428),(1172,428),"#c9d0c7",1)
    text(28,447,"Passes per edge in one period",21)
    for x,c,label in zip((385,555,740,925),colors,("1 pass","2 to 3 passes","4 to 7 passes","8+ passes")):
        line((x,464),(x+34,464),c,5)
        text(x+43,448,label,18)
    text(28,502,"Difference in the aligned strips",21)
    for x,c,txt in [(385,"#bcc8bf","Same count"),(620,"#ae3d1f","More at 35,592"),(920,"#176895","More at 35,156")]:
        line((x,517),(x+34,517),c,5)
        text(x+43,501,txt,18)
    image.resize((1200,560),Image.Resampling.LANCZOS).save(output,optimize=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--render", type=Path, help="write comparison plate (requires Pillow)")
    args = parser.parse_args()
    counts = comparison()
    if args.render:
        render(counts, args.render)
    print("6,605 common edges per repeat, 436 extra crossings for the 35,592-move traversal.")
