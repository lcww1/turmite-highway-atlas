"""Render the verified transverse support and measured crossing counts as SVG."""
from html import escape
from collections import Counter
from pathlib import Path
import sys
from bands import A,B,load,compare

def make(out):
    la,ha,a=load(out/'fifteen',A)
    lb,hb,b=load(out/'sixteen',B)
    ink='#153c40'; teal='#006460'; dark='#17585b'; orange='#b53f1d'
    neutral='#496460'; rule='#b8cdc4'; pale='#ebf2eb'; bg='#fcfbf7'
    items=['<svg xmlns="http://www.w3.org/2000/svg" width="1460" height="1210" viewBox="0 0 1460 1210" role="img" aria-labelledby="title desc">',
           '<title id="title">Two long highways share the same margins</title>',
           '<desc id="desc">After rotation the two repeating strips have matching margins. Both omit 62 edge positions at one margin and 21 at the other. A cut through 230 complete interior gaps changes one unweighted drawing into the other. Per segment, counts agree for the first 32 and 10 gaps inward from opposite margins.</desc>',
           '<style>text{font-family:Helvetica Neue,Arial,sans-serif;font-variant-numeric:tabular-nums}.serif{font-family:Georgia,Times New Roman,serif}.mono{font-family:Menlo,Consolas,monospace}.label{font-weight:700;letter-spacing:2px}</style>',
           '<defs><pattern id="slash" width="12" height="12" patternUnits="userSpaceOnUse"><rect width="12" height="12" fill="#f8e6d8"/><path d="M0 12L12 0" stroke="#cb754c" stroke-width="1.4"/></pattern></defs>']
    def box(x,y,w,h,fill):
        items.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}"/>')
    def line(x,y,u,v,colour=rule,width=1,dash=''):
        items.append(f'<path d="M{x} {y}L{u} {v}" stroke="{colour}" stroke-width="{width}" fill="none"'+(f' stroke-dasharray="{dash}"' if dash else '')+'/>')
    def txt(x,y,s,size=20,colour=ink,font='normal',anchor='start',weight='400'):
        items.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{colour}" class="{font}" text-anchor="{anchor}" font-weight="{weight}">{escape(str(s))}</text>')
    box(0,0,1460,1210,bg)
    txt(54,47,'HIGHWAY GEOMETRY     /     TWO RELATED RULES',16,orange,'label')
    txt(54,109,'Two long highways share the same margins',54,ink,'serif')
    txt(55,154,'Each drawing repeats after a shift of 14 cells along each axis. Between their matching margins, the wider strip',23,neutral)
    txt(55,185,'contains 230 extra diagonal gaps. Each extra gap contributes 28 undirected edges per repeat.',23,neutral)
    line(54,211,1405,211)
    txt(55,249,'Rule and least period',19,neutral,weight='600')
    txt(447,249,'Width in diagonal gaps',19,neutral,weight='600')
    txt(1398,249,'Edges per repeat',19,neutral,anchor='end',weight='600')
    scale=1
    for j,(word,n,t) in enumerate([(A,724,34911892),(B,494,1769928)]):
        y=270+j*84
        txt(55,y+19,word,23,ink,'mono')
        txt(55,y+48,f'{t:,} moves',19,neutral)
        x=447+(724-n)//2
        box(x,y+2,n*scale,35,teal)
        if j==0:
            box(x+247,y+2,230,35,'url(#slash)')
            box(x+273,y+7,178,25,'#f8e6d8')
            txt(x+362,y+26,'230 removed',19,orange,anchor='middle',weight='600')
            for p in (247,477):line(x+p,y+37,x+(p+(-115 if p==477 else 115)),y+86,orange,1.5)
        else:
            line(x+247,y-7,x+247,y+40,'#fff',2)
        txt(x-15,y+28,n,23,teal if j else ink,anchor='end',weight='600')
        txt(1398,y+30,'20,189' if j==0 else '13,749',33,ink,'serif',anchor='end')
    txt(55,439,'One central cut is shown. All 487 cuts that keep the two margins intact give the same unweighted drawing.',19,neutral)
    line(54,464,1405,464)
    txt(55,511,'The same 83 missing edges',34,ink,'serif')
    line(845,503,889,503,teal,4);txt(900,510,'Present in both',18,neutral)
    line(1101,503,1145,503,orange,3,'6 4');txt(1156,510,'Absent in both',18,neutral)
    txt(55,548,'Each diagram shows one spatial repeat across, with the strip turned so that its margins run horizontally.',19,neutral)
    for j,side in enumerate(('Lower','Upper')):
        left=55+705*j; top=619
        txt(left,595,f'{side} margin  ·  '+('62 missing' if not j else '21 missing'),23,ink,weight='600')
        # One spatial repeat in x+y, transverse levels at y-x.
        spacing=20
        for i in range(7):
            k=lb+i if j==0 else hb-i
            missing=0
            y=top+spacing*i
            for t in ['N','W']:
                for q in range(14):
                    has=b[k,t,q]>0
                    missing+=not has
                    pos=(2*q+k)%28
                    x=left+41+pos*spacing
                    dest=x+spacing*(1 if t=='N' else -1)
                    if j==0:y0,y1=y,y+spacing
                    else:y0,y1=y+spacing,y
                    line(x,y0,dest,y1,teal if has else orange,2.6 if has else 2.2,'' if has else '5 3')
            txt(left+6,y+15,i+1,15,neutral,anchor='middle')
            txt(left+631,y+15,missing,16,orange if missing else neutral,anchor='end',weight='600')
        txt(left,790,'Rows count inward. The right column counts absent edges.',17,neutral)
    line(54,814,1405,814)
    txt(55,860,'The numbers of crossings diverge',34,ink,'serif')
    line(847,855,891,855,teal,4);txt(903,861,'15 letters',18,neutral)
    line(1102,855,1146,855,orange,3,'7 5');txt(1157,861,'16 letters',18,neutral)
    txt(55,898,'Crossings per spatial repeat, averaged over 312 repeats for the shorter word and 24 for the longer one.',19,neutral)
    for j,(match,n) in enumerate([(32,42),(10,17)]):
        left=111+705*j; bottom=1121; width=555
        unit=width/(n-1)
        txt(left-56,945,('Lower' if not j else 'Upper')+f' margin  ·  first difference at gap {match+1}',21,ink,weight='600')
        box(left,968,(match-.5)*unit,153,pale)
        for h in range(0,251,125):
            y=bottom-h*.58
            line(left,y,left+width,y,rule)
            txt(left-12,y+6,h,16,neutral,anchor='end')
        for i in ([1,8,16,24,32,42] if not j else [1,5,10,14,17]):
            x=left+unit*(i-1)
            txt(x,bottom+26,str(i),16,neutral,anchor='middle')
        for tab,low,high,den,c,dash in [(a,la,ha,312,teal,''),(b,lb,hb,24,orange,'7 4')]:
            pts=[]
            for i in range(n):
                k=(high-i if j else low+i)
                value=sum(tab[k,t,q] for q in range(14) for t in ('N','W'))/den
                x=left+i*unit;y=bottom-value*.58
                pts.append((x,y))
            items.append('<polyline points="'+' '.join(f'{x:.2f},{y:.2f}' for x,y in pts)+f'" stroke="{c}" fill="none" stroke-width="3"'+(f' stroke-dasharray="{dash}"' if dash else '')+'/>')
            x,y=pts[match]
            items.append(f'<circle cx="{x}" cy="{y}" r="5" fill="{c}" stroke="white" stroke-width="1.4"/>')
        txt(left+width/2,bottom+57,'Diagonal gap counted inward',18,neutral,anchor='middle')
    items.append('</svg>')
    (out/'giant-margins.svg').write_text('\n'.join(items)+'\n')
if __name__=='__main__':
    root,out=map(Path,sys.argv[1:])
    compare(root,out)
    make(out)

