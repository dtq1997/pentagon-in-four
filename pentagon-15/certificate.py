"""Run python3 -B certificate.py. Requires only cells.json and Python 3.
r = exp(pi i/5). [a,b,c,d] means (a+b*r+c*r^2+d*r^3)/2.
The frame vertices are 3(1+r)r^(2j), 0 <= j < 5. The copies are
r^(2j) Q, r^(2j-1) conjugate(Q), r^(2j)(Q+r^2).
所有坐标加倍后只用整数. 逆时针凸块的有向边减去外框边, 在每条直线的
每个端点检查跳跃均为零. 绕数给出一般点单重覆盖, 再取闭包即可.
"""
from collections import Counter
import json
from pathlib import Path


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def turn(x, power):
    a, b, c, d = x
    for _ in range(power % 10):
        a, b, c, d = -d, a+d, b-d, c+d
    return a, b, c, d


def conjugate(x):
    a, b, c, d = x
    return a+b, -b, b-d, -b-c


def det(x, y):
    # 行列式除以 sin(pi/5), 用 1 和黄金比为基.
    a, b, c, d = x
    w, u, v, t = y
    return a*u-b*w+b*v-c*u+c*t-d*v, a*v-c*w+a*t-d*w+b*t-d*u


def sign(value):
    a, b = value
    A = 2*a+b
    if A*b >= 0:
        return (A+b > 0) - (A+b < 0)
    return 1 if (A > 0) == (A*A > 5*b*b) else -1


def edges(P):
    return zip(P, P[1:]+P[:1])


def direction(delta):
    for i in range(5):
        for j, v in enumerate(((1,0,0,0), (1,1,0,0))):
            if det(turn(v, i), delta) == (0, 0):
                return 2*i+j
    raise ValueError('unexpected edge direction')


def positive(P):
    need(len(P) >= 3 and len(set(P)) == len(P), 'invalid cell')
    for u, v in edges(P):
        for w in P:
            if w != u and w != v:
                need(sign(det(minus(v,u), minus(w,u))) > 0, 'nonconvex or clockwise cell')


def copies(P, shift, mirror):
    for j in range(0, 10, 2):
        yield [turn(p, j) for p in P]
        yield [turn(conjugate(p), j+mirror) for p in P[::-1]]
        yield [turn(plus(p, (0,0,shift,0)), j) for p in P]


def prove_zero(Q, shift=2, mirror=-1):
    # 反射后反转边界方向. 长边与若干条短边在共同端点处自然相消.
    events = Counter()
    def include(P, weight):
        for u, v in edges(P):
            k = direction(minus(v, u))
            events[k, u] += weight
            events[k, v] -= weight
    frame = [turn((6,6,0,0), j) for j in range(0,10,2)]
    positive(frame)
    include(frame, -1)
    for P in Q:
        positive(P)
        for image in copies(P, shift, mirror):
            include(image, 1)
    need(not any(events.values()), 'nonzero oriented boundary')


def components(Q):
    # 在本数据里, 每对凸块或由某条边所在直线严格分开, 或恰共一条整边.
    def separate(P, R):
        return any(all(sign(det(minus(v,u), minus(w,u))) < 0 for w in R) for u,v in edges(P))
    parent = list(range(len(Q)))
    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i
    exposed = {edge for P in Q for edge in edges(P)}
    for i,P in enumerate(Q):
        for j,R in enumerate(Q[:i]):
            common = set(edges(P)) & {(v,u) for u,v in edges(R)}
            if common:
                parent[root(i)] = root(j)
                for u,v in common:
                    exposed.remove((u,v))
                    exposed.remove((v,u))
            else:
                need(separate(P,R) or separate(R,P), 'unexpected contact')
    after = dict(exposed)
    need(len(after) == len(exposed) and set(after) == set(after.values()), 'nonsimple boundary')
    corners = sum(det(minus(v,u),minus(after[v],v)) != (0,0) for u,v in exposed)
    return len(set(map(root,range(len(Q))))), corners


def check_mutations(Q):
    for args in ((Q[1:],), (Q,3), (Q,2,0), ([Q[0][::-1]]+Q[1:],)):
        try:
            prove_zero(*args)
        except ValueError:
            continue
        raise ValueError('mutation not detected')


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('cells.json').read_text())
    need(all(len(v) == 4 and all(type(x) is int for x in v) for P in data for v in P), 'integer vertices')
    Q = [[tuple(v) for v in P] for P in data]
    prove_zero(Q)
    print('15 copies. Nonzero endpoint coefficients: 0.')
    print('Interior components and boundary corners per copy:', components(Q))
    check_mutations(Q)
    print('Rejected all four mutations.')
