"""Render the third drawing and locate the extra missing edges."""
from pathlib import Path
from html import escape
import sys,csv
def draw(out):
    table={}
    with (out/'extension/giant-edges.csv').open()as stream:
        for r in csv.DictReader(stream):
            k=int(r['lower'])
            if -99<=k<=-94:table[k,r['orientation'],int(r['x_mod'])]=int(r['edges'])
    with (out/'extension/extra-holes.csv').open()as stream:holes=[int(r['u'])for r in csv.DictReader(stream)]
    assert holes==[j for j in range(210)if j%30 in (2,7)]
    canvas=['<svg xmlns="http://www.w3.org/2000/svg" width="1460" height="1050" viewBox="0 0 1460 1050" role="img" aria-labelledby="title desc">',
            '<title id="title">Fourteen missing edges extend the spatial repeat</title>',
            '<desc id="desc">In the third giant, gaps at both margins still repeat every fourteen cells. A single interior row has two further omissions every thirty cells, forcing a repeat of two hundred and ten. Two neighbouring rows have sites with nineteen and twenty-two departures.</desc>',
            '<style>text{font-family:Helvetica Neue,Arial,sans-serif;font-variant-numeric:tabular-nums}.serif{font-family:Georgia,serif}.flag{font-weight:bold;letter-spacing:2px}.mono{font-family:Menlo,Consolas,monospace}</style>']
    ink='#153c40';teal='#006460';muted='#496460';line='#b8cdc4';bg='#fcfbf7';red='#ad3a18';purple='#694182'
    def text(x,y,msg,size=20,c=ink,anchor='start',kind='',weight=400):
        canvas.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{c}" text-anchor="{anchor}" class="{kind}" font-weight="{weight}">{escape(str(msg))}</text>')
    def path(x,y,a,b,c=line,w=1,dash=''):
        canvas.append(f'<path d="M{x} {y}L{a} {b}" stroke="{c}" stroke-width="{w}" stroke-dasharray="{dash or "none"}"/>')
    def box(x,y,w,h,c):
        canvas.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{c}"/>')
    def dot(x,y,r,c):
        canvas.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}" stroke="{bg}" stroke-width="1.5"/>')
    box(0,0,1460,1050,bg)
    text(54,47,'HIGHWAY GEOMETRY     /     THE NEXT LETTER',16,red,kind='flag')
    text(54,108,'Fourteen missing edges extend the spatial repeat',52,ink,kind='serif')
    text(55,157,'LLRLRRLRRRLLLLLLL',23,ink,kind='mono')
    text(358,157,'320,374,420 moves per period    ·    drift (+19,320, −19,320)    ·    1,510 diagonal gaps',22,muted)
    path(54,185,1406,185)
    text(55,234,'One common distance along the diagonal',34,ink,kind='serif')
    text(55,270,'Each coloured block shows one repeat. Both rows return to their starting patterns after 210 cells along each axis.',21,muted)
    left=279; scale=5.28
    for j,(n,c,label)in enumerate([(14,teal,'Two margins'),(30,red,'Extra omissions')]):
        y=303+90*j
        text(55,y+24,label,21,ink,weight=600)
        text(55,y+51,f'Every {n} cells',18,muted)
        for t in range(0,210,n):
            x=left+scale*t;w=n*scale-2
            box(x,y,w,51,c if j==0 else '#f5dfd3')
            if j:
                for offset in [2,7]:
                    a=x+offset*scale
                    path(a,y+4,a,y+47,red,4)
                text(x+w-12,y+33,str(n),19,red,'end',weight=600)
            else:text(x+w/2,y+33,str(n),19,'#fff','middle',weight=600)
    for x in range(0,211,30):
        p=left+scale*x;path(p,448,p,456,muted)
        text(p,480,x,17,muted,'middle')
    text(55,530,'The old margins omit 83 edges every 14 cells. They account for 1,245 missing positions here. The extra 14 all',21,muted)
    text(55,559,'lie in one gap, the 22nd from the low end. That leaves 632,941 occupied edges in one repeat of the drawing.',21,muted)
    path(54,591,1406,591)
    text(55,640,'Inside the 30-cell repeat',34,ink,kind='serif')
    path(763,632,808,632,teal,3);text(817,639,'Occupied',18,muted)
    path(950,632,995,632,red,4,'6 4');text(1004,639,'Missing',18,muted)
    dot(1153,631,8,purple);text(1171,639,'19 or 22 departures',18,muted)
    text(55,680,'Diagonal levels are labelled by x + y. The two missing edges start at −x equal to 2 and 7 modulo 30.',21,muted)
    # Rotate the grid to put the strip axis horizontally, with a common seam at u=−3 on level −97.
    size=20; x0=158; y0=740
    for g in range(-99,-93):
        y=y0+(g+99)*size
        for j in range(30):
            for t in ('N','W'):
                j0=(2*(j+3)+g+97)%60
                x=x0+j0*size
                struck=not table[g,t,j]
                path(x,y,x+size*(1 if t=='N'else -1),y+size,red if struck else teal,5 if struck else 2.4,'6 3'if struck else '')
    for g in (-99,-97,-95,-93):
        text(111,y0+(g+99)*size+6,str(g).replace('-','−'),17,muted,'end')
    for j in (2,7):
        x=x0+2*(j+3)*size
        path(x,726,x,y0+37,red,1.5)
        text(x,719,j,19,red,'middle',weight=600)
        dot(x,y0+40,7,red)
    for g in (-96,-95):
        x=x0+((2*(29+3)+g+97)%60)*size;y=y0+(g+99)*size
        dot(x,y,9,purple)
    text(55,923,'Two nearby sites have unusually long visit histories. Both have −x equal to 29 modulo 30. One has 19 departures',21,muted)
    text(55,954,'on level −96, the other 22 on level −95. Those 22 turns prevent the two shorter words from following this route.',21,muted)
    text(55,1012,'The edge pattern repeats after 210 cells. The full ordered path advances through 92 such repeats before its turns recur.',19,ink,weight=600)
    canvas.append('</svg>')
    (out/'third-giant.svg').write_text('\n'.join(canvas)+'\n')
if __name__=='__main__':draw(Path(sys.argv[1]))
