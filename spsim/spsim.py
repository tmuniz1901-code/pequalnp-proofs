"""SP-SIM: plucking error on the clique slice (finding 8ee9).
Setup (read from tasks 544bb40d892a, d02a0b6dd89e): v vertices of K_v, colourings f: [v] -> [c], c=k-1 colours, uniform over all c^v maps;
layer l = number of bichromatic pairs a<b with f(a)!=f(b); the slice is {f : layer(f)=l}; event E = f0=f1 and f2=f3 (monochromatic on both petals {0,1},{2,3});
error = |E and layer l| / |layer l| (exact Fraction); p = 1/c = 1/(k-1), so p^2 = 1/c^2; ratio = error/p^2.
Exact count by compositions: n_j = #vertices of colour j; weight multinomial; layer = C(v,2)-sum C(n_j,2). Standard library only."""
import sys, itertools
from fractions import Fraction as Fr
from math import comb, factorial
def comps(t, c):
    if c == 1: yield (t,); return
    for a in range(t+1):
        for r in comps(t-a, c-1): yield (a,)+r
def multi(n, parts):
    r = factorial(n)
    for p in parts: r //= factorial(p)
    return r
def tallies(v, c):
    """returns {layer: (total, event)} exact counts"""
    T = {}; E = {}
    pairs = comb(v, 2)
    for n in comps(v, c):
        l = pairs - sum(comb(x, 2) for x in n)
        T[l] = T.get(l, 0) + multi(v, n)
    if v >= 4:
        for m in comps(v-4, c):
            w = multi(v-4, m)
            for a in range(c):
                for b in range(c):
                    n = list(m); n[a] += 2; n[b] += 2
                    l = pairs - sum(comb(x, 2) for x in n)
                    E[l] = E.get(l, 0) + w
    return {l: (T[l], E.get(l, 0)) for l in T}
def brute(v, c, l):
    tot = ev = 0
    for f in itertools.product(range(c), repeat=v):
        if sum(f[a] != f[b] for a in range(v) for b in range(a+1, v)) == l:
            tot += 1; ev += f[0] == f[1] and f[2] == f[3]
    return tot, ev
if __name__ == '__main__':
    out = []
    P = lambda s: (print(s, flush=True), out.append(s))
    P('Reproduction (brute force vs counting): ')
    for v, c, l, et, ee in [(4, 2, 4, 6, 2), (5, 4, 8, 360, 24)]:
        b = brute(v, c, l); t = tallies(v, c)[l]
        P('v=%d k=%d layer %d: brute %s, formula %s, finding says (%d,%d): %s' % (v, c+1, l, b, t, et, ee, 'REPRODUCED' if b == t == (et, ee) else 'MISMATCH'))
    for v in range(4, 7):
        for c in range(2, 5):
            for l, (t, e) in tallies(v, c).items():
                if t <= 30000: assert brute(v, c, l) == (t, e)
    P('cross-check brute force == formula for all v<=6, c<=4 (layers with <=30000 maps): ok')
    VMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    P('\nFull tables: per v, per k (c=k-1 colours), per layer l: error=E/T (exact), p^2=1/c^2, ratio=error*c^2.  Only layers with E>0.')
    best = {}
    for v in range(4, VMAX+1):
        P('--- v=%d' % v)
        for c in range(2, min(v, 8)+1):
            tl = tallies(v, c)
            for l in sorted(tl):
                t, e = tl[l]
                if e == 0: continue
                err = Fr(e, t); r = err * c * c
                if v <= 8: P('v=%d k=%d l=%d  E=%d T=%d error=%s p^2=%s ratio=%s (%.4f)' % (v, c+1, l, e, t, err, Fr(1, c*c), r, float(r)))
                if v not in best or r > best[v][0]: best[v] = (r, c+1, l, err)
                key = (v, c)
    P('\nPer v: max ratio over all k<=9, layers: ')
    for v in sorted(best):
        r, k, l, err = best[v]; P('v=%d  max ratio %s (%.4f) at k=%d l=%d error=%s p^2=%s' % (v, r, float(r), k, l, err, Fr(1, (k-1)**2)))
    P('\nFamily A: k=3 (c=2), top layer (max bichromatic = floor(v^2/4)); and layers just below')
    for v in range(4, 21):
        tl = tallies(v, 2); l = max(tl); t, e = tl[l]; err = Fr(e, t)
        P('v=%d l=%d E=%d T=%d error=%s p^2=1/4 ratio=%s (%.4f)' % (v, l, e, t, err, err*4, float(err*4)))
    P('\nFamily B: k=v (c=v-1), layer = C(v,2)-2 [two same-colour pairs; v=5 gives 8]')
    for v in range(5, 13):
        c = v-1; tl = tallies(v, c); l = comb(v, 2)-2; t, e = tl[l]; err = Fr(e, t)
        P('v=%d k=%d l=%d E=%d T=%d error=%s p^2=1/%d ratio=%s (%.4f)' % (v, v, l, e, t, err, c*c, err*c*c, float(err*c*c)))
    open('results.txt', 'w').write('\n'.join(out) + '\n')
