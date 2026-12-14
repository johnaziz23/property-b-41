"""Generate the hat puzzle from geometry and text, with Pillow 11 on macOS.

One ID per person. The same two tries are shown first as a cross, then
as part of a checked 40-group example. The example explains one counting
test, not the entire proof. For the weighted tests see review/proof.md.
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
# Fix everybody except Sam. Across fails exactly when Sam wears red;
# down fails exactly when he wears blue. The other 38 groups stay mixed.
sam_tries = stages[2:4]
safe = [(0,2,4,5,6), (1,2,3,6,7), (0,1,2,7,8)]
pool = [g for g in combinations(range(9),5)
        if g not in safe and all(mixed(g,b) for b in sam_tries + [stages[-1]])]
groups = safe + [down,across] + Random(41).sample(pool,35)
assert len({frozenset(g) for g in groups}) == 40
assert all(len(set(g)) == 5 and mixed(g,stages[-1]) for g in groups)
assert [[g for g in groups if not mixed(g,b)] for b in sam_tries] == [[down],[across]]
assert sum(not mixed(g,b) for b in sam_tries for g in groups[3:]) == len(sam_tries)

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

def banner(section):
    txt(48,45,section,29,'body',align='l')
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
        status(500,687,'I win' if 2 in b else 'I lose',2 in b)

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

def grid(n):
    # One list, not 40 independent sets of people.
    for i,g in enumerate(groups[:n]):
        x=154+231*(i%4)
        y=314+59*(i//4)
        rect(x,y,217,54,27,CREAM,INK,1.8)
        for k,p in enumerate(g):
            face(x+(k-2)*41,y+2,.388,p,p in stages[2])

# Counts here mean "any collection of this many groups is winnable".
# The two historical bounds point in opposite directions. See HISTORY.md.
milestones = [
    ('1963', 'Erdős', 15),
    ('1995', 'Goldberg & Russell’s method', 27),
    ('2016', 'Aglave and colleagues', 28),
    ('2024', 'Grill & Linzmayer', 31),
    ('Nov 2026', 'Shuai Li’s team in Shanghai', 34),
    ('Dec 2026', 'John Aziz with ChatGPT', 40),
]

def records(count,ask=False):
    """One chart: historical guarantees, our starting question, then our result."""
    txt(500,143,'How many groups can I',61)
    txt(500,213,'always get right?',69)
    previous = milestones[-2][2]
    for j,(year,who,limit) in enumerate(milestones):
        ours = j==len(milestones)-1
        if (not ours and limit>count) or (ours and count<=previous):
            break
        num = count if ours else limit
        y=302+99*j
        txt(52,y,year,35,'headline',align='l')
        txt(262,y,who,37,'body',GREEN if ours else INK,'l')
        txt(947,y+12,str(num),59,'headline',GREEN,align='r')
        for k in range(40):
            colour=GREEN if k<num else '#E5DBCA'
            if ours and previous<=k<num:colour=YELLOW
            rect(61+k*20,y+41,16,22,3,colour)
    if count==previous:
        if ask:
            txt(500,869,'Could we add just one more?',54,'headline',BL)
        else:
            txt(500,844,'In November, the Shanghai team',44,'body')
            txt(500,913,'reported a win for any 34 groups.',46)
    elif count>previous:
        if count==40:
            txt(500,929,'We got six more. Here’s how.',49,'headline',GREEN)
        else:
            txt(500,929,'We got to 35. So we kept going.',47)

def row(g,y,blue,tag,mark=False,scale=1):
    # Leave Sam in the centre of each row so the eye can follow the switch.
    others=[p for p in g if p!=2]
    people=others[:2]+[2]+others[2:]
    assert sorted(people)==sorted(g)
    good=mixed(g,blue)
    txt(99,y,str(tag),44,'number')
    rect(500,y,620*scale,111*scale,55*scale,
         MINT if good else '#FFDFCF',GREEN if good else RD,3)
    for j,p in enumerate(people):
        x=500+(j-2)*118*scale
        if mark and p==2:dot(x,y,50*scale,YELLOW)
        face(x,y,.81*scale,p,p in blue)
    check(891,y,31,good)

def try_sam(which):
    banner('01    /    TRY BOTH HATS')
    txt(500,162,'Change only Sam’s hat.',66)
    txt(500,247,'These three groups stay mixed.',47,'body')
    for j,g in enumerate(safe):
        row(g,361+120*j,sam_tries[which],j+1,True)
    line([(48,691),(952,691)],INK,3)
    txt(500,788,'That leaves 37 groups.',60)
    txt(500,892,'At least one must spoil each try.',48,'body')

def caught(which):
    banner('02    /    FIND WHAT GOES WRONG')
    txt(500,156,'Remember the cross?',66)
    txt(500,235,'Here it is with Jo back in red.',47,'body')
    for j,g in enumerate((down,across)):
        y=407+255*j
        row(g,y,sam_tries[which],4+j,True,1.13)
        if mixed(g,sam_tries[which]):
            txt(500,y+109,'Both colours',40,'body',GREEN)
        else:
            txt(500,y+109,'All red' if which else 'All blue',43,'headline',RD if which else BL)
    if which:
        rich(907,[('Red',RD),(' spoils group 5.',INK)],60)
    else:
        rich(907,[('Blue',BL),(' spoils group 4.',INK)],60)

def tally(reveal):
    banner('03    /    KEEP SCORE')
    txt(500,158,'Two tries. Two losses.',64)
    txt(500,246,'Count one failure per single-colour group.',40,'body')
    for i,g in enumerate((down,across)):
        row(g,363+131*i,sam_tries[i],4+i,True)
    line([(48,604),(952,604)],INK,3)
    txt(500,696,'2 failures − 2 tries = 0',68,'headline',BL)
    if reveal:
        txt(500,825,'If every try fails, this score',48,'body')
        txt(500,909,'can never go below zero.',55)

def pattern(which):
    banner('04    /    COUNT THE OVERLAPS')
    txt(500,148,'Why four groups?',68)
    txt(500,236,'Three I got right, plus one more.',48,'body')
    for i,g in enumerate(safe):
        row(g,350+122*i,sam_tries[which],i+1,True)
    row(groups[3+which],738,sam_tries[which],4+which,True)
    txt(500,867,'Forget the names.',57)
    txt(500,938,'Just note who’s in which groups.',44,'body')

def reasoning(reveal):
    banner('05    /    CHECK EVERY PATTERN')
    txt(500,154,'We checked all the ways',59)
    txt(500,227,'four groups can overlap.',59)
    txt(500,408,'14,951',159,'headline',BL)
    txt(500,539,'patterns with the groups numbered',43,'body')
    line([(48,633),(952,633)],INK,3)
    if reveal:
        txt(500,722,'We used a computer to combine',44,'body')
        txt(500,789,'hundreds of tests into one score.',45,'body')
        txt(500,903,'Some tests counted more.',56)

def contradiction(reveal):
    banner('06    /    ADD IT ALL UP')
    txt(500,163,'If your list always beats me,',53)
    txt(500,235,'the total has to be',52,'body')
    txt(500,358,'zero or more.',89,'headline',BL)
    line([(48,478),(952,478)],INK,3)
    if reveal:
        txt(500,562,'But every single pattern',56)
        txt(500,673,'took points away.',79,'headline',RD)
        txt(500,816,'Adding negative numbers',47,'body')
        txt(500,889,'can’t get you to zero.',57)

def render(scene,t=1,n=40):
    global pen
    canvas=Image.new('RGB',(N*S,N*S),PAPER)
    pen=ImageDraw.Draw(canvas)
    if scene in (0,1,2,3,4):
        banner('PROPERTY B    /    ERDŐS & HAJNAL, 1961')
    if scene==0:
        txt(500,168,'You pick groups of five.',65)
        txt(500,259,'I give each person one hat.',53,'body')
        five(0,t)
        txt(500,814,'I win if every group has',56)
        rich(904,[('red',RD),(' AND ',INK),('blue',BL),('.',INK)],70)
    elif scene in (1,2):
        txt(500,153,'Sam’s in two groups.',72)
        txt(500,230,'He still only gets one hat.',44,'body')
        if scene==1:five(1,t)
        else:
            cross(2,t)
            caption('One group is all blue. I lose.')
    elif scene==3:
        rich(155,[('Give Sam a ',INK),('red',RD),(' hat.',INK)],72)
        cross(scene,t)
        if t>=.5:caption('Now the other group is all red!')
    elif scene==4:
        rich(155,[('Give Jo a ',INK),('blue',BL),(' hat.',INK)],73)
        cross(scene,t)
        if t>=.5:caption('Both groups are mixed. I win!')
    elif scene=='trap':
        banner('1969    /    ABBOTT & HANSON')
        txt(500,175,'Can you make me lose',66)
        txt(500,264,'no matter what I do?',66)
        for j in range(5):
            face(500+(j-2)*152,487,1.26,j,False)
        txt(500,696,'Yes. In 1969, two mathematicians',45,'body')
        txt(500,771,'found an unbeatable list of',48,'body')
        txt(500,898,'51 groups.',93,'headline',RD)
    elif scene=='question':
        banner('OUR PROOF    /    JOHN AZIZ WITH CHATGPT')
        txt(500,148,'Suppose you picked 40 groups',55)
        txt(500,220,'I could never beat.',65)
        grid(n)
        caption('Every way I hand out hats has to fail.',42)
    elif scene=='try':
        try_sam(n)
    elif scene=='catch':
        caught(n)
    elif scene=='tally':
        tally(n)
    elif scene=='pattern':
        pattern(n)
    elif scene=='reason':
        reasoning(n)
    elif scene=='sum':
        contradiction(n)
    elif scene=='history':
        banner('PROPERTY B    /    THE GUARANTEE')
        records(n,ask=t==0)
    elif scene=='win':
        banner('THE RESULT    /    PROPERTY B')
        txt(500,169,'So no list of 40 groups',64)
        txt(500,254,'can always beat me.',64)
        for j in range(5):
            face(500+(j-2)*152,479,1.26,j,j in (0,3))
        txt(500,683,'I can always get both colours',49,'body')
        txt(500,768,'into every group',62)
        txt(500,875,'at the same time.',65,'headline',GREEN)
    elif scene=='end':
        banner('THE THEOREM    /    PROPERTY B')
        txt(500,179,'I can always win at 40.',65)
        txt(500,286,'To make a win impossible,',52,'body')
        txt(500,365,'you need at least',55,'body')
        txt(500,507,'41 groups.',111,'headline',BL)
        line([(48,652),(952,652)],INK,3)
        txt(500,761,'m(5) ≥ 41',101,'number')
        txt(500,910,'Lean 4 checked the proof.',45,'body')
    else:
        raise ValueError(scene)
    return canvas.resize((N,N),Image.Resampling.LANCZOS)

story=[]
def hold(ms,*params):story.append((ms,params))
def change(stage):
    for i in range(1,10):hold(60,stage,i/10)
hold(2290,0,0);change(0);hold(1560,0)
for i in range(1,11):hold(70,1,i/10)
hold(2250,2)
for stage in (3,4):
    hold(500,stage,0);change(stage);hold(1760,stage)
hold(3470,'trap',0)
# Keep the chart in place as the visitor goes from the prior guarantee to 40.
for count,ms in [(15,880),(27,720),(28,720),(31,820),(34,2620)]:
    hold(ms,'history',1,count)
hold(2090,'history',0,34)
for count in range(35,41):
    hold(1530 if count==35 else 2330 if count==40 else 300,'history',1,count)
for n in range(4,41,4):hold(80,'question',1,n)
hold(2930,'question')
for scene,first,second in [('try',2460,1370),('catch',2080,1590),
                           ('tally',2470,2450),('pattern',2510,1290),
                           ('reason',2040,2860),('sum',2100,2950)]:
    hold(first,scene,1,0)
    hold(second,scene,1,1)
hold(2550,'win')
hold(3700,'end')
chart = [p for _,p in story if p[0]=='history']
assert [p[2] for p in chart]==[15,27,28,31,34,34,35,36,37,38,39,40]
assert sum(p[0]=='history' and q[0]!='history' for (_,p),(_,q) in zip(story[1:],story))==1
assert story.index(next(item for item in story if item[1][0]=='question')) > max(
    i for i,(_,p) in enumerate(story) if p[0]=='history')

def make():
    sample=[render(*p) for p in [
        (0,0),(2,),(3,),(4,),('trap',),('question',),('try',1,0),('try',1,1),
        ('catch',1,0),('catch',1,1),('tally',1,1),('pattern',1,0),
        ('reason',1,1),('sum',1,1),('win',),('history',1,40),('end',),('history',1,34),('history',0,34),('history',1,35)]]
    if '--check' in sys.argv:
        page=Image.new('RGB',(1480,1850),PAPER)
        for i,f in enumerate(sample):
            page.paste(f.resize((370,370),Image.Resampling.LANCZOS),(370*(i%4),370*(i//4)))
        page.save(ROOT/'check.png')
        return
    strip=Image.new('RGB',(N*2,N*2))
    for j,i in enumerate([2,8,14,15]):strip.paste(sample[i],(j%2*N,j//2*N))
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
