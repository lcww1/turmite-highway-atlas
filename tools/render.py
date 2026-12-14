"""Render atlas plates from first-full-onset physical traces. Requires Pillow."""
import argparse
import hashlib
import subprocess
import tempfile
from compact_periods import LONG, compact
import csv
from math import ceil
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parents[1]
PAPER = "#f8f6ef"
INK = "#172c2e"
BLUE = "#27676d"
ORANGE = "#bd4826"
MUTED = "#596865"
GRID = "#e2e4db"
S = 2

def render(trace_name, period, dx, dy, target):
    if trace_name in LONG:
        a = LONG[trace_name]
        assert [period,dx,dy]==[a[k] for k in ("period","dx","dy")]
        with tempfile.TemporaryDirectory() as folder:
            d = Path(folder)
            x,y,_ = compact(trace_name,d)
            subprocess.run(["c++","-O3","-std=c++17",ROOT/"tools/long_geometry.cpp","-o",d/"geometry"],check=True)
            dimensions = list(map(int,subprocess.check_output([d/"geometry",d]).split()))
            assert dimensions==a["size"]
            w,h,xmin,ymax,_,_ = dimensions
            raw = (d/"raster.bin").read_bytes()
            assert hashlib.sha256(raw).hexdigest()==a["raster_sha256"]
            mask = Image.frombytes("L",(w,h),raw).point([0]+[255]*255)
            bounds = [(xmin,ymax),(xmin+(w-1)//2,ymax-(h-1)//2)]
            panels([(x,y),*bounds,(x+dx,y+dy)],dx,dy,target,mask)
        return
    render_trace(ROOT / "data/traces" / (trace_name + ".csv"), period, dx, dy, target)


def render_trace(trace, period, dx, dy, target):
    with trace.open() as stream:
        points = [(int(r["x"]), int(r["y"])) for r in csv.DictReader(stream)]
    assert len(points) == period
    points.append((points[0][0] + dx, points[0][1] + dy))
    panels(points,dx,dy,target)


def panels(points, dx, dy, target, mask=None):
    image = Image.new("RGB", (1000*S, 470*S), PAPER)
    draw = ImageDraw.Draw(image)
    def text(x, y, s, size, color=INK):
        draw.text((x*S, y*S), s, font=ImageFont.load_default(size=size*S), fill=color)
    def line(coords, color, width=1):
        draw.line([(round(x*S),round(y*S)) for x,y in coords], fill=color, width=max(1,round(width*S)))
    def panel(left, right, copies):
        xmin=min(x for x,y in points)+min(0,(copies-1)*dx)
        xmax=max(x for x,y in points)+max(0,(copies-1)*dx)
        ymin=min(y for x,y in points)+min(0,(copies-1)*dy)
        ymax=max(y for x,y in points)+max(0,(copies-1)*dy)
        scale=min((right-left-40)/max(xmax-xmin,1), (319-36)/max(ymax-ymin,1))
        cx=(left+right)/2; cy=228
        def project(x,y):
            return (cx+(x-(xmin+xmax)/2)*scale, cy-(y-(ymin+ymax)/2)*scale)
        # A grid in physical lattice units, aligned to the actual origin.
        unit=next(n*10**k for k in range(6) for n in (1,2,5) if n*10**k*scale>=28)
        gx=(xmin+xmax)/2-(cx-left)/scale
        gy=(ymin+ymax)/2-(387-cy)/scale
        for i in range(ceil(gx/unit),ceil((gx+(right-left)/scale)/unit)):
            xx=project(i*unit,0)[0];line([(xx,70),(xx,387)],GRID,0.6)
        for i in range(ceil(gy/unit),ceil((gy+317/scale)/unit)):
            yy=project(0,i*unit)[1];line([(left,yy),(right,yy)],GRID,0.6)
        if mask is not None:
            # The mask has a mark at each visited vertex and crossed edge midpoint.
            w,h = mask.size
            dims = tuple(max(1,round((d-1)*S*scale/2)+1) for d in (w,h))
            layer = mask.resize(dims,Image.Resampling.BOX).point(lambda p:min(255,p*3))
        for k in range(copies):
            colour = ORANGE if k==copies-1 else BLUE
            if mask is None:
                path=[project(x+k*dx,y+k*dy) for x,y in points]
                line(path, colour, min(3.2,max(0.85,scale*0.32)))
            else:
                x,y = project(points[1][0]+k*dx,points[1][1]+k*dy)
                left_px,top_px = round(x*S),round(y*S)
                image.paste(colour,(left_px,top_px,left_px+layer.width,top_px+layer.height),layer)
        for point, fill in ((project(*points[0]),PAPER),(project(points[-1][0]+(copies-1)*dx,points[-1][1]+(copies-1)*dy),INK)):
            xx,yy=point; rad=3.6
            draw.ellipse([(int((xx-rad)*S),int((yy-rad)*S)),(int((xx+rad)*S),int((yy+rad)*S))],fill=fill,outline=INK,width=S)
        xx=left+3; yy=414; n=unit*scale
        line([(xx,yy-3),(xx,yy),(xx+n,yy),(xx+n,yy-3)],MUTED)
        text(xx,yy+5,f"{unit} lattice cell"+("s" if unit!=1 else ""),13,MUTED)
    text(27,19,"Twelve consecutive periods",23)
    text(658,19,"One period",23)
    line([(634,14),(634,448)],GRID)
    panel(25,610,12)
    panel(655,978,1)
    text(840,426,"North is up",14,MUTED)
    image.resize((1000,470),Image.Resampling.LANCZOS).save(target,optimize=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word",nargs="?")
    args=parser.parse_args()
    with (ROOT/"data/highways.csv").open() as f:
        rows=list(csv.DictReader(f))
    selected=[r for r in rows if not args.word or r["rule"]==args.word]
    if not selected:parser.error("unknown rule")
    seen=set()
    for row in selected:
        name=row["trace_rule"]
        if row["image"] not in seen:
            render(name,int(row["least_period"]),int(row["dx"]),int(row["dy"]),ROOT/row["image"])
            seen.add(row["image"])
