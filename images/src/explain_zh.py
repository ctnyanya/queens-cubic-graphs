# Draws the explanatory figure (language: zh)
import json, math
from small_boards import al, kind
J=json.load(open('small-boards.json')); COL=['#2a78d6','#1f9d6b','#e07b1a','#8a4fd0']; RED='#d3303a'
def crown(x,y,s,t='',fill='#23252b'):
    p=[(-.5,-.28),(-.27,.02),(0,-.46),(.27,.02),(.5,-.28),(.4,.42),(-.4,.42)]
    d='M'+' L'.join(f'{x+a*s:.1f},{y+b*s:.1f}' for a,b in p)+'Z'
    dots=''.join(f'<circle cx="{x+a*s:.1f}" cy="{y+b*s:.1f}" r="{s*.075:.1f}" fill="{fill}"/>' for a,b in((-.5,-.32),(0,-.5),(.5,-.32)))
    return f'<path d="{d}" fill="{fill}" stroke="{fill}" stroke-width="{s*.06:.1f}" stroke-linejoin="round"/>{dots}<text x="{x}" y="{y+s*.33:.1f}" font-size="{s*.42:.0f}" fill="#fff" text-anchor="middle" font-weight="700">{t}</text>'
def cells(N,c): return ''.join(f'<rect x="{i*c}" y="{j*c}" width="{c}" height="{c}" fill="{"#efe7d3" if (i+j)%2 else "#fbf7ec"}"/>' for i in range(N) for j in range(N))+f'<rect x="0" y="0" width="{N*c}" height="{N*c}" fill="none" stroke="#b9ae94" stroke-width="2"/>'
def ln(a,b,col,w=5,dash=''): return f'<line x1="{a[0]:.1f}" y1="{a[1]:.1f}" x2="{b[0]:.1f}" y2="{b[1]:.1f}" stroke="{col}" stroke-width="{w}" stroke-linecap="round" {f"stroke-dasharray={chr(34)}{dash}{chr(34)}" if dash else ""}/>'
def svg(w,h,body): return f'<svg width="{w}" height="{h}" viewBox="-3 -3 {w} {h}">{body}</svg>'
def board(N,P,E,c,names,errs=(),miss=(),size=.62,w=5):
    q=[((x+.5)*c,(N-1-y+.5)*c) for x,y in P]; s=cells(N,c)
    for i,j in E:
        if al(P[i],P[j]): s+=ln(q[i],q[j],COL[kind(P[i],P[j])],w)
    for i,j in miss: s+=ln(q[i],q[j],'#9a9a9a',4,'3 11')
    for i,j in errs: s+=ln(q[i],q[j],RED,7,'14 10')
    return svg(N*c+6,N*c+6,s+''.join(crown(*p,c*size,names[k]) for k,p in enumerate(q)))
def net(pos,P,E,names,W,r=23):
    s=''.join(ln(pos[i],pos[j],COL[kind(P[i],P[j])]) for i,j in E)
    return svg(W,W,s+''.join(f'<circle cx="{x}" cy="{y}" r="{r}" fill="#fff" stroke="#23252b" stroke-width="3"/><text x="{x}" y="{y+r*.36}" font-size="{r*1.05:.0f}" text-anchor="middle" font-weight="700" fill="#23252b">{names[k]}</text>' for k,(x,y) in enumerate(pos)))
def ring(n,R,c,off=0): return [(c+R*math.sin(2*math.pi*k/n+off),c-R*math.cos(2*math.pi*k/n+off)) for k in range(n)]
L='ABCDEFGHIJ'; pr=J['prism']; P=[tuple(p) for p in pr['P']]; E=pr['E']
# check: aligned iff adjacent
def pairs(P,E):
    S={frozenset(e) for e in E}; n=len(P)
    return [(i,j) for i in range(n) for j in range(i) if al(P[i],P[j]) and frozenset((i,j)) not in S],[(i,j) for i,j in E if not al(P[i],P[j])]
assert pairs(P,E)==([],[]) and len(E)==9
B=P[:]; B[0]=(0,2); ex,ms=pairs(B,E); assert ex==[(5,0)] and [set(m) for m in ms]==[{0,2}], (ex,ms)
c=66; one=cells(5,c); q=(1.5*c,2.5*c)
for a,b,k in (((q[0],8),(q[0],5*c-8),0),((8,q[1]),(5*c-8,q[1]),1),((8,q[1]+q[0]-8),(q[0]+q[1]-8,8),2),((8,q[1]-q[0]+8),(q[0]+2.5*c-8,5*c-8),3)): one+=ln(a,b,COL[k],6)
one=svg(5*c+6,5*c+6,one+crown(*q,c*.72))
posn=ring(3,150,175,0)+ring(3,62,175,0); posn=[(x,y+30) for x,y in posn]
k4=J['k4']; cu=J['cube']; pet=dict(N=9,P=[(8,5),(5,8),(1,8),(2,7),(0,5),(8,0),(5,6),(1,0),(2,6),(0,1)],E=[(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(4,9),(5,7),(7,9),(9,6),(6,8),(8,5)])
for g in (k4,cu,pet): assert pairs([tuple(p) for p in g['P']],g['E'])==([],[])
def pair(g,pos,W,c,w=4):
    Q=[tuple(p) for p in g['P']]; return f'<div class="mini">{net(pos,Q,g["E"],L,W,15)}<span class="ar">→</span>{board(g["N"],Q,g["E"],c,L,size=.74,w=w)}</div>'
sq=lambda a,b:[(a,b),(a,a),(b,a),(b,b)]
html=f'''<meta charset="utf-8"><style>
*{{box-sizing:border-box;margin:0}} body{{width:1000px;padding:40px 44px 44px;background:#fff;color:#23252b;font-family:"WenQuanYi Zen Hei",sans-serif;font-size:25px;line-height:1.55}}
h1{{font-size:40px;margin-bottom:22px}} h2{{font-size:30px;margin-bottom:8px}} section{{border-top:2px solid #e3dfd4;padding:26px 0 28px}}
.row{{display:flex;gap:34px;align-items:center;margin-top:14px}} .ar{{font-size:46px;color:#8b8678}} .mini{{display:flex;align-items:center;gap:18px;margin-top:18px}}
.cap{{font-size:21px;color:#5d5a52;text-align:center;margin-top:4px}} b.r{{color:{RED}}} svg{{display:block;flex:none}} svg text{{font-family:"DejaVu Sans","Liberation Sans",sans-serif}} .mini .ar{{font-size:36px}} p+p{{margin-top:10px}} .lab{{width:178px;flex:none}}
</style><h1>皇后摆图：题目在问什么</h1>
<section><h2>1. 皇后怎么攻击</h2><div class="row">{one}<div><p>皇后能沿<b>横、竖、两条斜线</b>攻击，多远都行。</p><p>四种颜色代表四种方向，下面都这样画。</p></div></div></section>
<section><h2>2. 要做的事：把一张图变成一盘皇后</h2>
<div class="row"><div>{net(posn,P,E,L,356)}<div class="cap">给你的图：每个点连 3 条线</div></div><span class="ar">→</span><div>{board(4,P,E,88,L)}<div class="cap">摆出来的棋盘：每个点变成一个皇后</div></div></div>
<p style="margin-top:16px">左边有线的 9 对，右边都互相攻击。比如 A 的线连着 B、C、D，皇后 A 就正好打到 B、C、D。</p><p>左边没线的 6 对，右边谁也打不到谁。比如 A 和 F。</p></section>
<section><h2>3. 摆错是什么样</h2><div class="row">{board(4,B,E,88,L,errs=ex,miss=ms)}<div><p>只把 A 往上挪两格，就错了两处：</p><p><b class="r">红虚线：</b>A 和 F 没有线，却打上了。</p><p><b>灰点线：</b>A 和 C 有线，却打不到了。</p><p>难就难在，两种错都不能有。</p></div></div></section>
<section><h2>4. 结论：不管给什么图，都摆得出来</h2>
<div class="mini"><div class="lab">4 个点</div>{pair(k4,[(90,20),(90,105),(20,150),(160,150)],180,72)[18:-6]}</div>
<div class="mini"><div class="lab">8 个点</div>{pair(cu,[(20,180),(20,20),(180,20),(180,180),(70,130),(70,70),(130,70),(130,130)],200,46)[18:-6]}</div>
<div class="mini"><div class="lab">10 个点</div>{pair(pet,ring(5,105,125)+ring(5,52,125),250,36)[18:-6]}</div>
<p style="margin-top:22px">每个点连 3 条线的图，不管多大，都能这样摆（本仓库给出证明）。</p><p>18 个点以内的 45982 张连通图，还用两种独立的程序逐一检查过。</p></section>'''
open('explain_zh.html','w').write(html)
