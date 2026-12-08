"""The exact rational box cover behind `TauTrack/Szpiro/MontgomeryBoxes.lean`.

S78 lane E, 8 Dec 2026.

Bisects [0, 1/2] x [0.86, 1.31] with exact rationals until each box is certified by corner bounds
(exp >= cub(W/4)^4, pi and sqrt 3 bracketed), lies in the near-rho+1 region excluded by `hfar`, or
lies below the arc x^2 + y^2 = 1. Prints the leaf counts (85 certified boxes) and writes the Lean
case tree to OUT/parts.lean and OUT/main.lean (OUT = first argument, default '.').
Usage: python scripts/numerics/szpiro_montgomery_boxes.py /tmp/out
"""
import sys
from fractions import Fraction as F
import math
PLO=F('3.141592'); PHI=F('3.141593'); CLO=F('1.1547004'); R3LO=F('1.7320508')
TH=F(7,20); D=10**6
def floorD(q): return F(math.floor(q*D),D)
def ceilD(q): return F(math.ceil(q*D),D)
def cub(z): return 1+z+z*z/2+z**3/6
def isqrt_floor(q):
    # rational s with s^2 <= q, s = floor(sqrt(q)*D)/D
    s=F(math.isqrt(math.floor(q*D*D)),D)
    while s*s>q: s-=F(1,D)
    return s
def leaf_data(x0,x1,y0,y1):
    if x1*x1+y1*y1<1: return ('empty',)
    sl=isqrt_floor(1-x1*x1)
    if sl>y0: ye=sl; via='arc'
    else: ye=y0; via='y0'
    A=(1-x0)**2
    B3=ceilD(max(A/ye+ye-CLO, A/y1+y1-CLO))
    if B3<=TH: return ('near',ye,via,B3)
    B2=ceilD(x1*x1/y1+y1-CLO)
    Ap=1-x0+x0*x0
    M=ceilD(max(Ap/ye+ye, Ap/y1+y1))
    d=CLO-1/ye
    W1=floorD(min(PLO*d,PHI*d)); W2=floorD(min(-PLO*B2,-PHI*B2)); W3=floorD(min(-PLO*B3,-PHI*B3))
    ok = all(cub(W/4)>=0 for W in (W1,W2,W3)) and \
        F(21,40)*PHI*(M-R3LO) <= 2*(cub(W1/4)**4+cub(W2/4)**4+cub(W3/4)**4-3)
    if ok: return ('ok',ye,via,B2,B3,M,W1,W2,W3)
    return ('split',)
def build(x0,x1,y0,y1,depth=0):
    d=leaf_data(x0,x1,y0,y1)
    if d[0]!='split': return {'box':(x0,x1,y0,y1),'leaf':d}
    assert depth<16
    if (x1-x0)>(y1-y0):
        m=(x0+x1)/2
        return {'box':(x0,x1,y0,y1),'axis':'x','m':m,
                'kids':[build(x0,m,y0,y1,depth+1),build(m,x1,y0,y1,depth+1)]}
    m=(y0+y1)/2
    return {'box':(x0,x1,y0,y1),'axis':'y','m':m,
            'kids':[build(x0,x1,y0,m,depth+1),build(x0,x1,m,y1,depth+1)]}
def count(t,c):
    if 'leaf' in t: c[t['leaf'][0]]=c.get(t['leaf'][0],0)+1
    else:
        for k in t['kids']: count(k,c)
    return c

sys.setrecursionlimit(10000)

def dec(q):
    q=F(q); neg=q<0; q=abs(q)
    n,d=q.numerator,q.denominator
    a=b=0
    while d%2==0: d//=2; a+=1
    while d%5==0: d//=5; b+=1
    assert d==1, q
    k=max(a,b)
    num=n*(10**k)//q.denominator
    s=str(num).rjust(k+1,'0')
    s=(s[:-k]+'.'+s[-k:]).rstrip('0').rstrip('.') if k>0 else s
    return '(-'+s+')' if neg else s

TARGET='SixTermAt x y'
def leaves(t):
    return 1 if 'leaf' in t else sum(leaves(k) for k in t['kids'])

def leaf_code(t,ind,orig,used):
    x0,x1,y0,y1=t['box']; d=t['leaf']; p=' '*ind
    def use(*names):
        for n in names:
            if n in orig: used.add(n)
    if d[0]=='empty':
        use('hx','hb','hy','hd','hn')
        return [p+'exact (box_empty hx hb hy hd hn (by norm_num)).elim']
    ye,via=d[1],d[2]
    hye='hc' if via=='y0' else '(box_ye hx hb hy hn (by norm_num))'
    if via=='y0': assert ye==y0
    use('hc') if via=='y0' else use('hx','hb','hy','hn')
    if d[0]=='near':
        B3=d[3]
        use('ha','hx2','hd','hfar')
        return [p+f'exact (box_near ha hx2 {hye} hd (ye := {dec(ye)}) (y1 := {dec(y1)})',
                p+f'  (B3 := {dec(B3)}) (by norm_num) hfar).elim']
    _,ye,via,B2,B3,M,W1,W2,W3=d
    use('ha','hb','hd')
    return [p+f'exact sixTerm_box {dec(x0)} {dec(x1)} {dec(ye)} {dec(y1)} {dec(B2)} {dec(B3)}',
            p+f'  {dec(M)} {dec(W1)} {dec(W2)} {dec(W3)} ha hb',
            p+f'  {hye} hd (by norm_num [cub])']

parts=[]
def tree_code(t,ind,mkparts,orig,used):
    p=' '*ind
    if 'leaf' in t: return leaf_code(t,ind,orig,used)
    if mkparts and leaves(t)<=8:
        name=f'sixTermFar_part{len(parts)}'
        parts.append((name,t))
        for n in ['ha','hb','hc','hd','hx','hx2','hy','hn','hfar']:
            if n in orig: used.add(n)
        return [p+f'exact {name} ha hb hc hd hx hx2 hy hn hfar']
    m=dec(t['m']); v='x' if t['axis']=='x' else 'y'
    lo,hi=('ha','hb') if v=='x' else ('hc','hd')
    out=[p+f'rcases le_or_gt {v} {m} with h | h']
    out+=[p+f'· replace {hi} : {v} ≤ {m} := h']+tree_code(t['kids'][0],ind+2,mkparts,orig-{hi},used)
    out+=[p+f'· replace {lo} : {m} ≤ {v} := h.le']
    out+=tree_code(t['kids'][1],ind+2,mkparts,orig-{lo},used)
    return out

OUT=sys.argv[1] if len(sys.argv)>1 else '.'
T=build(F(0),F(1,2),F(86,100),F(131,100))
print(count(T,{}),file=sys.stderr)
ALL={'ha','hb','hc','hd','hx','hx2','hy','hn','hfar'}
main=tree_code(T,2,True,set(ALL),set())
out=[]
k=0
while k<len(parts):
    name,t=parts[k]; k+=1
    x0,x1,y0,y1=t['box']
    used=set()
    body=tree_code(t,2,False,set(ALL),used)
    u=lambda n: n if n in used else '_'+n
    out.append(f'theorem {name} {{x y : ℝ}} ({u("ha")} : {dec(x0)} ≤ x) '
               f'({u("hb")} : x ≤ {dec(x1)}) '
               f'({u("hc")} : {dec(y0)} ≤ y)')
    out.append(f'    ({u("hd")} : y ≤ {dec(y1)}) ({u("hx")} : 0 ≤ x) ({u("hx2")} : x ≤ 1 / 2) '
               f'({u("hy")} : 0 < y)')
    out.append(f'    ({u("hn")} : 1 ≤ x ^ 2 + y ^ 2) '
               f'({u("hfar")} : 7 / 20 < (1 - x) ^ 2 / y + y - 2 / √3) :')
    out.append('    SixTermAt x y := by')
    out+=body
    out.append('')
open(OUT+'/parts.lean','w').write('\n'.join(out)+'\n')
open(OUT+'/main.lean','w').write('\n'.join(main)+'\n')
print(len(parts),'parts', max(len(l) for l in out+main),'max line',file=sys.stderr)
