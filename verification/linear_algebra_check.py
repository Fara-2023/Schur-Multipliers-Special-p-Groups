#!/usr/bin/env python3
"""Independent linear-algebra check of the numerical invariants of the paper
"Schur multipliers and non-abelian tensor and exterior squares of special p-groups".

What it does (pure Python 3, no GAP, no external packages):
  * reads the SCAN records printed by GAP_programs/Table3.g (log: results/Table3.log),
    which contain, for each special p-group G of order 3^5, 3^6, 5^5, the data
    (d, rho, beta, f) extracted by GAP together with the GAP-computed abelian invariants;
  * recomputes, over F_p, the numbers  eps = C(d,3) - dim J,  mu = dim(J cap S(G)),
    tau = dim(J cap P(G)),  b = dim P(G)   (J = image of the Jacobi map, P(G), S(G) as in the paper);
  * evaluates the formulas of Theorems 1.1 and 1.4 and the capability criteria of Theorem 1.3 from these numbers
    and compares them with the values computed by GAP (Schur multiplier, exterior square, tensor square, J_2, epicentre).

usage:  python3 linear_algebra_check.py [path/to/Table3.log]
exit status 0 if every comparison agrees, 1 otherwise.
This script checks the theorems on a finite family of groups; it is not a proof.
"""
import ast, collections, sys
from itertools import combinations
from math import comb, log

LOG = sys.argv[1] if len(sys.argv) > 1 else 'results/Table3.log'
text = open(LOG, encoding='utf-8', errors='replace').read().replace('\\\n', '')
scan, tinv, j2, cur = {}, {}, {}, None
for l in text.split('\n'):
    if l.startswith('SCAN|'):
        r = ast.literal_eval(l[5:]); scan[(r[0], r[1])] = r
    elif l.startswith('TENSOR_RESULT|'):
        f = l.split('|'); cur = (int(f[1]), int(f[2]))
    elif l.startswith('TENSOR_INVARIANTS|'): tinv[cur] = ast.literal_eval(l.split('|', 1)[1])
    elif l.startswith('J2_INVARIANTS|'): j2[cur] = ast.literal_eval(l.split('|', 1)[1])
print('records read: SCAN %d, tensor squares %d, J_2 %d' % (len(scan), len(tinv), len(j2)))

def rank_mod(rows, p):
    M = [[x % p for x in r] for r in rows if any(x % p for x in r)]
    rk, ncol = 0, (len(M[0]) if M else 0)
    for c in range(ncol):
        piv = next((r for r in range(rk, len(M)) if M[r][c] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = pow(M[rk][c], -1, p); M[rk] = [(x * inv) % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] % p:
                fc = M[r][c]; M[r] = [(x - fc * y) % p for x, y in zip(M[r], M[rk])]
        rk += 1
    return rk

def nullspace(rows,p,n):
    A=[[x%p for x in row] for row in rows]; piv=[]; k=0
    for j in range(n):
        z=next((i for i in range(k,len(A)) if A[i][j]),None)
        if z is None: continue
        A[k],A[z]=A[z],A[k]; a=pow(A[k][j],-1,p); A[k]=[(a*x)%p for x in A[k]]
        for i in range(len(A)):
            if i!=k:
                a=A[i][j]; A[i]=[(x-a*y)%p for x,y in zip(A[i],A[k])]
        piv.append(j); k+=1
    res=[]
    for j in set(range(n))-set(piv):
        v=[0]*n; v[j]=1
        for i,l in enumerate(piv): v[l]=-A[i][j]%p
        res.append(v)
    return res
profiles={}
def F(m):                     # F(m) = C(r,3) + C(s,2), m = C(r,2) + s, 0 <= s < r  (F(0) = 0)
    if m == 0: return 0
    r = 2
    while comb(r + 1, 2) <= m: r += 1
    s = m - comb(r, 2); return comb(r, 3) + comb(s, 2)

lg = lambda x, p: round(log(x, p)) if x > 1 else 0
def split(inv, p):            # (number of C_p factors, number of C_{p^2} factors)
    c = collections.Counter(inv); assert set(c) <= {p, p * p}, c
    return c.get(p, 0), c.get(p * p, 0)

bad, nd, kt = [], 0, {}
dec = collections.Counter(); undecided, capable_und = [], []
for key, S in sorted(scan.items()):
    p, d, rho, beta, f = S[2], S[3], S[4], S[5], S[6]
    B = {(i, j): co for i, j, co in beta}
    def bet(i, j):
        if i == j: return [0] * rho
        return B.get((i, j), [0] * rho) if i < j else [(-x) % p for x in B.get((j, i), [0] * rho)]
    N = rho * d
    def vec(w, m):
        v = [0] * N
        for a in range(rho): v[a * d + m] = w[a] % p
        return v
    add = lambda u, v: [(x + y) % p for x, y in zip(u, v)]
    J = [add(add(vec(bet(i, j), l), vec(bet(j, l), i)), vec(bet(l, i), j)) for i, j, l in combinations(range(d), 3)]
    P = []
    for i in range(d):
        P.append(vec(f[i], i))
        for j in range(i + 1, d): P.append(add(vec(f[i], j), vec(f[j], i)))
    Sg = [vec(f[i], m) for i in range(d) for m in range(d)]
    rJ = rank_mod(J, p) if J else 0; rP = rank_mod(P, p); rS = rank_mod(Sg, p)
    eps = comb(d, 3) - rJ; mu = rJ + rS - rank_mod(J + Sg, p); tau = rJ + rP - rank_mod(J + P, p); b = rP
    k, t = comb(d, 2) - rho, rank_mod(f, p)
    Bd, Ed = 2 * comb(d + 1, 3), d * (d - 1) * (2 * d + 5) // 6
    Td, Jd = d * (d * d + 3 * d - 1) // 3, d * (d + 1) * (2 * d + 1) // 6
    errs = []
    if p**t != S[9]: errs.append('exact power rank')
    if b != t * (2 * d - t + 1) // 2: errs.append('b formula')
    m1, m2 = split(S[7], p); e = m1 + 2 * m2                      # GAP: Schur multiplier
    if e != Bd - k * (d - 1) - b + tau + eps: errs.append('Thm 1.1(i)')
    q = comb(t, 2) - mu + tau
    if not 0 <= m2 <= min(k, e - k, q): errs.append('Thm 1.1(iv) bound on sigma')
    if (k == 0 or t == 0) and m2: errs.append('Thm 1.1(ii): k=0 or exp p => M(G) elementary abelian')
    a1, a2 = split(S[12], p)                                       # GAP: exterior square
    a = Ed - k * d + eps - t * d - comb(t, 2) + 2 * mu - tau
    if (a2, a1) != (q, a): errs.append('Thm 1.4(i) exterior square')
    t1, t2 = split(tinv[key], p)                                   # GAP: tensor square
    if (t2, t1) != (q, a + comb(d + 1, 2)): errs.append('Thm 1.4(i) tensor square')
    j1, jj = split(j2[key], p)
    if j1 + 2 * jj != Jd - k * (d - 1) + eps - b + tau: errs.append('Thm 1.4(i) |J_2|')
    if t == 0 and (a2 or t2 or jj): errs.append('Thm 1.4(ii): exp p => squares elementary abelian')
    if k == 0 and jj: errs.append('Thm 1.4(i): k=0 => J_2 elementary abelian')
    capable = (S[8] == 1)                                          # GAP: |Z^*(G)| = 1
    verdict = None
    if t == 1: verdict = False
    elif F(k + t + 1) < d and (t == 0 or mu - tau < t - 1 or F(k + t) < t - 1): verdict = True
    if verdict is None:
        undecided.append(key); capable_und.append(key) if capable else None
    else:
        dec[verdict == capable] += 1
        if verdict != capable: errs.append('Thm 1.3 capability')
    pairs=list(combinations(range(d),2)); K=nullspace([[bet(i,j)[a] for i,j in pairs] for a in range(rho)],p,len(pairs))
    theta=[vec(f[i],j) for i,j in pairs]
    image=[[sum(x*y[h] for x,y in zip(v,theta))%p for h in range(N)] for v in K]
    sigma=rank_mod(J+P+image,p)-rank_mod(J+P,p)
    if sigma!=m2: errs.append('exact sigma')
    if (j1,jj)!=(m1+comb(d+1,2),m2): errs.append('exact J2')
    annih=nullspace(J+P,p,N)
    equations=[[u[a*d+i] for a in range(rho)] for i in range(d) for u in annih]
    zdim=rho-rank_mod(equations,p)
    if p**zdim!=S[8]: errs.append('exact epicenter')
    zspace=nullspace(equations,p,rho)
    if p**(zdim+t-rank_mod(zspace+f,p))!=S[10]: errs.append('exact epicenter-power intersection')
    if F(k+t+1)<d and not S[11]: errs.append('Thm1.3(ii)')
    if t>=2 and mu-tau<t-1 and S[10]!=1: errs.append('Thm1.3(iii)')
    if e>Bd-k*(d-1)+F(k) or (e==Bd-k*(d-1)+F(k)) != (eps==F(k) and (t==0 if k<=4 else tau==b)): errs.append('Thm1.2')
    profiles[key]=((d,rho,k,t),(eps,mu,tau,b),(e,sigma,q,a),zdim,(m1,m2),(t1,t2),(j1,jj))
    nd += 1
    if errs: bad.append((key, errs))
    kt[key] = (k, t)
print('groups checked: %d | groups with a disagreement: %d' % (nd, len(bad)))
for x in bad: print('  DISAGREEMENT', x)
print('capability: decided by Theorem 1.3 in %d cases (agreeing with GAP: %d); undecided %d; capable among undecided: %s'
      % (sum(dec.values()), dec[True], len(undecided), capable_und))
print('k=0 groups: %d | exponent-p groups (t=0): %d' % (sum(1 for v in kt.values() if v[0] == 0), sum(1 for v in kt.values() if v[1] == 0)))
assert len(scan)==len(tinv)==len(j2)==79 and scan.keys()==tinv.keys()==j2.keys()
print('Extended audit: exact sigma, exact J2 factors, exact epicenter, equality and capability inclusions checked.')
sys.exit(1 if bad else 0)
