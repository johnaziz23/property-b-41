"""Generate the hat puzzle from geometry and text, with Pillow 11 on macOS.

One ID per person. The central person is drawn only once. The larger
example is checked below, but does not serve as evidence for the theorem.
"""
from pathlib import Path
from math import sin, cos, pi
from functools import lru_cache
from itertools import combinations
from random import Random
import sys
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).parent
N, S = 1000, 2
PAPER = '#FFF7E6'
INK = '#171C32'
CREAM = '#FFFCF4'
RED, BLUE = '#F24234', '#2262EB'
RD, BL = '#BA271F', '#1445BA'
GREEN, MINT, YELLOW = '#006651', '#DBF4DA', '#FFCE39'
across, down = (0,1,2,3,4), (5,6,2,7,8)
# Sam 2 and Jo 0. The people above and below Sam always wear blue.
stages = [frozenset(), frozenset([2]), frozenset(down),
          frozenset(down)-{2}, (frozenset(down)-{2})|{0}]

def mixed(group,blue):
    return 0 < len(blue.intersection(group)) < 5

assert [(mixed(across,b),mixed(down,b)) for b in stages[2:]] == [
    (True,False),(False,True),(True,True)]
pool = [r for r in combinations(range(9),5) if mixed(r,stages[-1])
        and set(r) not in (set(across),set(down))]
rng = Random(41)
groups = [across,down]+rng.sample(pool,38)
assert len({frozenset(r) for r in groups}) == 40
assert all(len(set(r)) == 5 and mixed(r,stages[-1]) for r in groups)

@lru_cache(None)
def font(size,style):
    family,index = {'headline':('Avenir Next',8), 'body':('Avenir Next',0),
                    'label':('Avenir Next',2),'number':('HelveticaNeue',1)}[style]
    return ImageFont.truetype('/System/Library/Fonts/'+family+'.ttc',round(size*S),index=index)

def coords(*x):return tuple(round(S*t) for t in x)
def lw(n):return max(1,round(S*n))
def rect(x,y,w,h,r,fill,border=None,bw=3):
    pen.rounded_rectangle(coords(x-w/2,y-h/2,x+w/2,y+h/2),lw(r),fill,border,lw(bw))
def dot(x,y,r,fill,border=None,bw=3,ry=None):
    h=ry if ry is not None else r
    pen.ellipse(coords(x-r,y-h,x+r,y+h),fill,border,lw(bw))
def line(points,c=INK,w=3):
    pen.line([coords(x,y) for x,y in points],fill=c,width=lw(w),joint='curve')
def poly(points,c):pen.polygon([coords(x,y) for x,y in points],fill=c)
def curve(x,y,r,ry,a,b,col,w):
    pen.arc(coords(x-r,y-ry,x+r,y+ry),a,b,fill=col,width=lw(w))
def txt(x,y,t,size,style='headline',col=INK,align='c'):
    f=font(size,style)
    l,u,r,b=f.getbbox(t)
    a=x*S-{'l':l,'c':(l+r)/2,'r':r}[align]
    assert 19*S<=a+l and a+r<=981*S,(t,(r-l)/S)
    pen.text((round(a),round(y*S-(b+u)/2)),t,font=f,fill=col)
def rich(y,words,size):
    f=font(size,'headline')
    l,u,r,b=f.getbbox(''.join(t for t,_ in words))
    x=(S*N-r-l)/2
    assert x>=22*S
    for t,c in words:
        pen.text((round(x),round(y*S-(b+u)/2)),t,font=f,fill=c)
        x+=f.getlength(t)
def ease(t):
    t=max(0,min(1,t))
    return t*t*(3-2*t)
def check(x,y,r,good):
    dot(x,y,r,GREEN if good else INK)
    if good:line([(x-.55*r,y),(x-.14*r,y+.37*r),(x+.56*r,y-.42*r)],CREAM,.20*r)
    else:
        for z in (-1,1):line([(x-.39*r,y-z*.39*r),(x+.39*r,y+z*.39*r)],CREAM,.22*r)

# Original vector portraits. Face shape, hair, glasses and ears stay fixed
# when a hat moves. Units are local to the centre of each portrait.
skins=['#FFBC81','#A96342','#FFD09A','#F1A368','#7F4933','#E58652','#FFDDB4','#BB714A','#FFD59A']
hair=['#99401E','#241C25','#522B23','#372437','#1B1A23','#352837','#C35B22','#312432','#5A321F']
def face(x,y,s,i,blue,hop=0,blink=False):
    skin=skins[i]; h=hair[i]
    def e(a,b,w,k,c,edge=None,v=3):
        dot(x+a*s,y+b*s,w*s,c,edge,v*s,k*s)
    def box(a,b,w,k,r,c,edge=None,v=3):
        rect(x+a*s,y+b*s,w*s,k*s,r*s,c,edge,v*s)
    def ln(ps,c=INK,v=3):line([(x+a*s,y+b*s) for a,b in ps],c,v*s)
    def arc(a,b,w,k,p,q,c=INK,v=3):
        curve(x+a*s,y+b*s,w*s,k*s,p,q,c,v*s)
    if i in (0,1,3,5,7):
        box(0,20,92,70,27,h,INK)
    if i in (0,1,6):
        for sign in (-1,1):
            for j in range(3):
                e(sign*(42+(j%2)*4),11+13*j,12,13,h,INK,2.5)
    for sign in (-1,1):
        e(sign*38,23,10,11,skin,INK)
    box(0,14,77,83,34,skin,INK,3.5)
    if i in (4,5,8):
        arc(0,20,37,34,4,176,h,9)
    for sign in (-1,1):
        a=sign*16
        if i in (2,5):
            box(a,17,29,25,12,skin,INK,3.6)
        if blink:ln([(a-4,18),(a+4,18)],INK,3)
        else:e(a,17,3.2,5,INK)
        if i in (0,3,6,8):e(24*sign,28,6.5,3.9,'#EE7353')
        if i in (0,6):
            for j in range(3):e((18+5*j)*sign,27+j%2*3,1.15,1.15,h)
    if i in (2,5):ln([(-3,15),(3,15)],INK,3)
    if i in (1,3,6,7):
        pen.pieslice(coords(x-11*s,y+22*s,x+11*s,y+43*s),0,180,fill=INK)
        arc(0,35,7,6,20,160,'#FD9884',3)
    else:arc(0,30,11,10,12,168,INK,3.6)
    if i==8:
        e(-7,30,8,3.5,h);e(7,30,8,3.5,h)
    # Knit caps
    t=-hop
    c,sh=(BLUE,BL) if blue else (RED,RD)
    pen.pieslice(coords(x-43*s,y+(t-52)*s,x+43*s,y+(t+32)*s),180,360,fill=c,outline=INK,width=lw(3.4*s))
    arc(0,t-10,18,39,200,340,sh,2.5)
    e(0,t-53,11,11,c,INK,3)
    box(0,t-8,94,22,8,c,INK,3.6)
    for j in range(-36,37,9):ln([(j,t-13),(j,t-3)],sh,2)
    box(0,t-8,18,12,3,CREAM,INK,1.7)
    if blue:box(0,t-8,7,7,1,c)
    else:e(0,t-8,3.5,3.5,c)

def banner():
    txt(48,45,'THE HAT PUZZLE',25,'body',align='l')
    txt(952,45,'JOHN AZIZ',25,'body',align='r')
    line([(48,79),(952,79)],INK,3)
def status(x,y,word,good):
    f=font(33,'body')
    w=f.getlength(word)/S
    check(x-w/2-12,y,19,good)
    txt(x+16,y,word,33,'body',GREEN if good else INK)
def caption(s,size=43):
    txt(500,934,s,size,'body')
def swap(t):return sin(t*pi)**2
def five(phase,t):
    a=0 if phase==0 else ease(t)
    y=504+65*a
    s=1.40-.54*a
    b=stages[1 if phase==1 or t>=.5 else 0]
    if a>0:
        rect(500,y,116,116+452*a,58,'#DBE9FF',BL,4)
    rect(500,y,886-90*a,207-91*a,95-37*a,MINT if 2 in b else '#FFDDCF',
         GREEN if 2 in b else RD,4)
    if a>0:
        # The crossing remains a single person.
        for k in [-2,-1,1,2]:
            face(500,y+113*k*a,.86*a,[5,6,None,7,8][k+2],True)
    for i in across:
        x=500+(i-2)*(172-5*a)
        face(x,y,s,i,i in b,hop=(18*swap(t) if phase==0 and i==2 else 0))
    if phase==0:
        status(500,687,'Both colours' if 2 in b else 'All red',2 in b)

def cross(stage,t):
    # Horizontal and vertical groups have exactly one common member.
    b=stages[stage-1 if stage>2 and t<.5 else stage]
    xok,yok=mixed(across,b),mixed(down,b)
    y=569
    rect(500,y,116,568,58,MINT if yok else '#DAE8FF',GREEN if yok else BL,4)
    rect(500,y,796,116,58,MINT if xok else '#FFDDCF',GREEN if xok else RD,4)
    # Bring the vertical boundaries back into view at the overlap.
    for x in (444,556):
        line([(x,512),(x,626)],GREEN if yok else BL,3.5)
    for k,i in enumerate(down):
        if k!=2:face(500,y+113*(k-2),.86,i,i in b)
    who=0 if stage==4 else 2
    for i in across:
        x=500+(i-2)*167
        if i==who:dot(x,y,52,YELLOW)
        face(x,y,.86,i,i in b,hop=13*swap(t) if i==who and stage>2 else 0)
    if who==2:
        txt(294,430,'Sam',40)
        line([(338,449),(430,517)],INK,5)
        poly([(449,531),(422,524),(436,507)],INK)
    else:
        txt(166,429,'Jo',37)
        line([(166,460),(166,477)],INK,4)
        poly([(166,499),(156,477),(176,477)],INK)
    status(741,373,'Mixed' if yok else 'All blue',yok)
    line([(577,374),(631,374)],GREEN if yok else BL,3)
    status(250,732,'Mixed' if xok else 'All red',xok)
    line([(251,643),(251,686)],GREEN if xok else RD,3)

def grid(n=40,accent=False):
    b=stages[-1]
    for i,g in enumerate(groups):
        x=154+231*(i%4);y=315+59*(i//4)
        if i>=n:
            rect(x,y,217,54,27,CREAM,'#DFD6C5',2)
            continue
        rect(x,y,217,54,27,YELLOW if accent and i>=34 else CREAM,INK,1.8)
        for k,p in enumerate(g):
            face(x+(k-2)*41,y+2,.388,p,p in b)
def render(scene,t=1,n=40):
    global pen
    canvas=Image.new('RGB',(N*S,N*S),PAPER)
    pen=ImageDraw.Draw(canvas)
    banner()
    if scene==0:
        txt(500,178,'One hat per person.',79)
        rich(288,[('Red',RD),(' or ',INK),('blue',BL),('.',INK)],80)
        five(0,t)
        txt(500,820,'Every group of five needs',55,'body')
        txt(500,892,'both colours.',60)
    elif scene in (1,2):
        txt(500,153,'Sam’s in two groups.',72)
        txt(500,230,'He still only gets one hat.',44,'body')
        if scene==1:five(1,t)
        else:
            cross(2,t)
            caption('One group is all blue.')
    elif scene==3:
        rich(155,[('Give Sam a ',INK),('red',RD),(' hat.',INK)],72)
        cross(scene,t)
        if t>=.5:caption('Now the other group is all red!')
    elif scene==4:
        rich(155,[('Give Jo a ',INK),('blue',BL),(' hat.',INK)],73)
        cross(scene,t)
        if t>=.5:caption('Both groups have both colours.')
    elif scene==5:
        txt(500,144,'Can you pick 40 groups of five',54)
        txt(500,218,'that make this impossible?',56)
        grid(n)
        caption('People can be in lots of groups.',43)
    elif scene==6:
        txt(500,148,'No. We proved it works',69)
        txt(500,228,'for ANY 40 groups of five.',55,'body')
        grid(n,True)
        caption('We raised the guarantee from 34 to 40.',39)
    else:
        txt(500,173,'To force a group to wear',61)
        txt(500,252,'all red or all blue, you need',58)
        for j in range(5):face(237+j*132,409,1.11,j,False)
        txt(500,602,'at least 41 groups.',83)
        txt(500,734,'m(5) ≥ 41',86,'number',BL)
        line([(48,851),(952,851)],INK,3)
        txt(500,917,'AI-assisted proof in Lean 4',39,'body')
    return canvas.resize((N,N),Image.Resampling.LANCZOS)

story=[]
def hold(ms,*params):story.append((ms,params))
def change(stage):
    for i in range(1,10):hold(60,stage,i/10)
hold(2450,0,0);change(0);hold(1320,0)
for i in range(1,11):hold(70,1,i/10)
hold(2830,2)
for stage in (3,4):
    hold(660,stage,0);change(stage);hold(1900,stage)
for n in range(4,41,4):hold(80,5,1,n)
hold(2400,5)
hold(3250,6)
hold(4190,7)

def make():
    sample=[render(*p) for p in [(0,0),(0,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1)]]
    if '--check' in sys.argv:
        page=Image.new('RGB',(1480,740),PAPER)
        for i,f in enumerate(sample):
            page.paste(f.resize((370,370),Image.Resampling.LANCZOS),(370*(i%4),370*(i//4)))
        page.save(ROOT/'check.png')
        return
    strip=Image.new('RGB',(N*2,N*2))
    for j,i in enumerate([0,2,6,7]):strip.paste(sample[i],(j%2*N,j//2*N))
    palette=strip.quantize(208,method=Image.Quantize.MEDIANCUT)
    images=[render(*p).quantize(palette=palette,dither=Image.Dither.NONE) for _,p in story]
    durations=[ms for ms,p in story]
    path=ROOT/'property-b-41.gif'
    images[0].save(path,format='GIF',save_all=True,append_images=images[1:],
                   duration=durations,loop=0,disposal=1,optimize=False)
    with Image.open(path) as f:
        assert f.info['loop']==0 and f.size==(N,N)
        elapsed=0
        for i in range(f.n_frames):
            f.seek(i); f.load()
            elapsed+=f.info['duration']
        assert elapsed==sum(durations)
        print(f.n_frames,elapsed,path.stat().st_size)
if __name__=='__main__':make()
