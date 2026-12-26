"""Run with Python 3, using the standard library only.
r = exp(2 pi i / n), f = r + 1/r. A vertex [a,b,c,d] denotes
(a+b*f+(c+d*f)*r)/D. The frame starts at vertex P and turns by r.
A motion [j,e,x] sends z to x+r^j*z if e=1, x+r^j*conj(z) if e=-1.
Each motion acts on the WHOLE list of cells.

After orienting all convex cells counterclockwise, collect starts minus
ends per point and unoriented direction. Zero residual at every endpoint
means zero on every open subsegment of the boundary difference. Winding
numbers give multiplicity one inside the frame and zero outside, away
from finitely many segments. Taking closures gives an exact dissection.
"""
from pathlib import Path
from collections import Counter
from functools import lru_cache
import json


def check(b, message):
    if not b:
        raise ValueError(message)


def point(p):
    check(len(p) == 4 and all(type(x) is int for x in p), 'integer coordinates')
    return tuple(p)


def sub(p,q):
    return tuple(a-b for a,b in zip(p,q))


def audit(data):
    n,D = data['n'], data['D']
    check(n == 10, 'regular decagon')
    k = 6
    check(type(D) is int and D > 0, 'common denominator')
    a,b = {10:(1,1),12:(3,0)}[n]  # f^2 = a+b*f

    def turn(p,j):
        u,v,w,t = p
        for _ in range(j % n):
            u,v,w,t = -w,-t,u+a*t,v+w+b*t
        return u,v,w,t

    def mirror(p):
        u,v,w,t = p
        return u+a*t,v+w+b*t,-w,-t

    def det(p,q):  # determinant divided by sin(2 pi/n), multiplied by D^2
        u,v,w,t = p
        U,V,W,T = q
        return u*W-w*U+a*(v*T-t*V), u*T+v*W-w*V-t*U+b*(v*T-t*V)

    def positive(h):
        u,v = h
        x = 2*u+b*v
        if x*v >= 0:
            return x+v > 0
        return (x > 0) == (x*x > (4*a+b*b)*v*v)

    dirs = [turn(z,j) for j in range(n//2) for z in ((1,0,0,0),(1,0,1,0))]
    @lru_cache(maxsize=None)
    def direction(d):
        for i,v in enumerate(dirs):
            if det(v,d) == (0,0):
                return i
        raise ValueError('edge direction')

    def boundary(cells):
        events = Counter()
        for cell in cells:
            P = list(map(point,cell))
            check(len(set(P)) == len(P) >= 3, 'invalid polygon')
            for u,v in zip(P,P[1:]+P[:1]):
                d = sub(v,u)
                for w in P:
                    if w != u and w != v:
                        check(positive(det(d,sub(w,u))), 'cell orientation or convexity')
                i = direction(d)
                events[i,u] += 1
                events[i,v] -= 1
        return {z:t for z,t in events.items() if t}

    origin = point(data['P'])
    frame = boundary([[turn(origin,j) for j in range(n)]])
    prototype = boundary(data['cells'])
    check(len(data['motions']) == k, 'copy count')
    residual = Counter(frame)
    for j,e,x in data['motions']:
        check(type(j) is int and type(e) is int and abs(e)==1, 'isometry')
        x = point(x)
        for (i,p),t in prototype.items():
            q = turn(p if e==1 else mirror(p),j)
            v = tuple(y+z for y,z in zip(q,x))
            residual[(2*j+e*i)%n,v] -= e*t
    check(not any(residual.values()), 'nonzero boundary difference')
    return n,k,len(data['cells']),len(prototype)


if __name__ == '__main__':
    doc = json.loads(Path(__file__).with_name('cells.json').read_text())
    n,k,count,keys = audit(doc)
    print(n,'sides,',k,'whole copies,',count,'convex cells per copy.')
    print('Nonzero direction/endpoint counts after subtracting the frame: 0.')
