#!/usr/bin/env python3
"""Exact check of four congruent polygonal sets in a regular heptagon.
Python standard library. No arithmetic involving approximations.

Let z = exp(2 pi i / 7) and r = z + 1/z. Each group of six integers
(a,b,c,d,e,f) represents ((a+b*r+c*r^2) + (d+e*r+f*r^2)*z)/8.
An input line lists the vertices of one strictly convex polygon in CCW order.
P is their union. S is conjugation and G(w) = z^3*w+(1-z^6)/4.
We check cancellation of the positively oriented boundaries of the polygons
in P,G(P),S(P),S(G(P)), minus the boundary of the unit regular heptagon.
A record is keyed by a point and an unoriented direction, so collinear
subdivision points cancel. Area is also checked.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def mul(x,y):
    a,b,c=x
    d,e,f=y
    u=b*f+c*e
    v=c*f
    # r^3 = 1 + 2r - r^2, r^4 = -1 - r + 3r^2
    return a*d+u-v,a*e+b*d+2*u-v,a*f+b*e+c*d-u+3*v
def det(x,y):return sub(mul(x[:3],y[3:]),mul(y[:3],x[3:]))
zero=(0,0,0)
@lru_cache(None)
def sign(x):
    if x==zero:return 0
    a,b,c=x
    # The unique root r in (1,2) of X^3+X^2-2X-1 lies in (l/h,(l+1)/h).
    l,h=1,1
    while True:
        v=a*h*h+b*l*h+c*l*l
        radius=abs(b)*h+abs(c)*(2*l+1)
        if abs(v)>radius:return 1 if v>0 else -1
        l,h=2*l+1,2*h
        if l*l*l+l*l*h-2*l*h*h-h*h*h>0:l-=1

def R(x):
    a,b,c,d,e,f=x
    return -d,-e,-f,a+f,b+d+2*f,c+e-f
def S(x):
    a,b,c,d,e,f=x
    return a+f,b+d+2*f,c+e-f,-d,-e,-f
def orbit(x):
    out=[]
    for _ in range(7):
        out.append(x)
        x=R(x)
    return out
T=orbit((8,0,0,0,0,0))
translation=tuple(x//4 for x in sub(T[0],T[6]))
def G(x):return add(R(R(R(x))),translation)
directions=T+orbit(sub(T[1],T[-1]))
@lru_cache(None)
def direction(e):
    if not any(e):raise ValueError('zero edge')
    for j,d in enumerate(directions):
        if det(d,e)==zero:return j
    raise ValueError(('unexpected edge direction',e))
def edges(p):return zip(p,p[1:]+p[:1])
def polygons(lines):
    for line in lines:
        a=list(map(int,line.split()))
        if not a:continue
        if len(a)%6:raise ValueError('incomplete vertex')
        yield [tuple(a[i:i+6]) for i in range(0,len(a),6)]
def read(path):
    with open(path,encoding='ascii') as f:return list(polygons(f))
def audit(P):
    chain=Counter()
    area=zero
    def draw(p,coeff):
        nonlocal area
        for u,v in edges(p):
            j=direction(sub(v,u))
            chain[u,j]-=coeff
            chain[v,j]+=coeff
            area=(add if coeff==1 else sub)(area,det(u,v))
    draw(T,-1)
    if not P:raise ValueError('empty certificate')
    for i,p in enumerate(P,1):
        if len(p)<3 or len(set(p))!=len(p):raise ValueError(('bad polygon',i))
        for u,v in edges(p):
            e=sub(v,u)
            for x in p:
                if x!=u and x!=v and sign(det(e,sub(x,u)))<=0:
                    raise ValueError(('not strictly convex CCW',i,p))
        q=list(map(G,p))
        draw(p,1)
        draw(q,1)
        draw(list(map(S,p)),-1)
        draw(list(map(S,q)),-1)
    bad=[(k,v) for k,v in chain.items() if v]
    if bad:raise ValueError(('uncancelled endpoint records',len(bad),bad[:4]))
    if area!=zero:raise ValueError(('nonzero area difference',area))
    print('PASS:',len(P),'convex polygons in P,',sum(map(len,P)),'edges in P')
    print('Uncancelled endpoint records: 0. Exact area difference: 0.')
if __name__=='__main__':
    audit(read(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('prototype.txt')))
