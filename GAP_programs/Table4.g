# ====================================================================================================
# Table 4 -- Named presentations identified among the 79 exhaustive inputs (p = 3, 5)
# Packages: GAP 4.16.1 with SmallGrp 1.7.0, ANUPQ 3.3.3 and AutPGrp 1.12.0.
# Run:      gap -A -q Table4.g > Table4.log
# Output:   one line per computation, each starting with a tag (NAMEDID); nothing is read from or written to files.
# ====================================================================================================
SizeScreen([100000, 24]);
if LoadPackage("smallgrp") <> true then Error("SmallGrp could not be loaded"); fi;
if LoadPackage("anupq") <> true then Error("ANUPQ could not be loaded"); fi;
if LoadPackage("autpgrp") <> true then Error("AutPGrp could not be loaded"); fi;

# Build the special p-group with data (d, rho, beta, f); beta = list of [i, j, coordinates] (0-based, i<j).
GroupFromBetaF := function(p, d, rho, beta, f)
  local F, g, w, rels, i, j, a, b, prodw, Q, epi;
  F := FreeGroup(d + rho);
  g := List([1..d], i -> F.(i)); w := List([1..rho], a -> F.(d+a));
  prodw := function(cs) local r, a; r := One(F);
    for a in [1..rho] do r := r * w[a]^cs[a]; od; return r; end;
  rels := [];
  for i in [1..d] do Add(rels, g[i]^p / prodw(f[i])); od;
  for a in [1..rho] do Add(rels, w[a]^p); od;
  for a in [1..rho] do for i in [1..d] do Add(rels, Comm(w[a], g[i])); od; od;
  for i in [0..d-1] do for j in [i+1..d-1] do          # commutators not listed in beta are trivial
    b := First(beta, y -> y[1] = i and y[2] = j);
    if b = fail then Add(rels, Comm(g[i+1], g[j+1]));
    else Add(rels, Comm(g[i+1], g[j+1]) / prodw(b[3])); fi;
  od; od;
  Q := F / rels;
  epi := EpimorphismPGroup(Q, p, 3);
  return Image(epi);
end;

# Identification of a p-group with a group of the Small Groups library by explicit isomorphism tests.
# IdGroup is not implemented for the orders 3^7, 5^6 and 7^5, so ANUPQ's IsIsomorphicPGroup is used: an
# identifier is recorded only if IsIsomorphicPGroup(G, SmallGroup(n,i)) returned true.
# InvG: cheap isomorphism invariants of a p-group of class <= 2 (used to pre-filter the library).
InvG := function(G)
  local Z, D;
  Z := Centre(G); D := DerivedSubgroup(G);
  return [ Size(G), RankPGroup(G), Size(Z), Size(D), AbelianInvariants(Z), AbelianInvariants(D),
           AbelianInvariants(G), Exponent(G), Size(Agemo(G, PrimePGroup(G))), NilpotencyClassOfGroup(G) ];
end;

# rec(n, N, ncand, cand, ids, filter_ms, iso_ms): ids = all library numbers i with G isomorphic to SmallGroup(n, i)
IdentLib := function(G)
  local n, N, i, H, inv, cand, ids, t0, t1;
  t0 := Runtime();
  n := Size(G); N := NumberSmallGroups(n); inv := InvG(G);
  cand := []; ids := [];
  for i in [1..N] do
    H := SmallGroup(n, i);
    if InvG(H) = inv then Add(cand, i); fi;
  od;
  t1 := Runtime();
  for i in cand do
    if IsIsomorphicPGroup(G, SmallGroup(n, i)) then Add(ids, i); fi;
  od;
  return rec(n := n, N := N, ncand := Length(cand), cand := cand, ids := ids,
             filter_ms := t1 - t0, iso_ms := Runtime() - t1);
end;

# One named group r = [name, d, rho, beta, f] for the prime p: IdGroup where the library supports it, and always IdentLib.
# Line:  NAMEDID|p|name|order|IdGroup or fail|N|candidates|ids|filter ms|iso ms|class|exponent|rank|invariants of Z(G)
NamedID := function(p, r)
  local G, n, idg, res;
  G := GroupFromBetaF(p, r[2], r[3], r[4], r[5]);
  n := Size(G);
  idg := fail; if IdGroupsAvailable(n) then idg := IdGroup(G); fi;
  res := IdentLib(G);
  Print("NAMEDID|", p, "|", r[1], "|", n, "|", idg, "|", res.N, "|", res.ncand, "|", res.ids, "|",
        res.filter_ms, "|", res.iso_ms, "|", NilpotencyClassOfGroup(G), "|", Exponent(G), "|", RankPGroup(G), "|",
        AbelianInvariants(Centre(G)), "\n");
end;

# Named groups (name, d, rho, beta, f), all of order p^5 (p = 3, 5) or p^6 (p = 3).
NamedList := [
 ["Phi4(1^5)",                   3, 2, [[0,2,[1,0]],[1,2,[0,1]]],                  [[0,0],[0,0],[0,0]]],
 ["Phi4(221)b",                  3, 2, [[0,2,[1,0]],[1,2,[0,1]]],                  [[0,0],[1,0],[0,1]]],
 ["Phi4(2111)a (G_noncap,1)",    3, 2, [[0,2,[1,0]],[1,2,[0,1]]],                  [[0,0],[0,0],[0,1]]],
 ["P2 (Mazur)",                  3, 2, [[0,2,[0,1]],[1,2,[1,0]]],                  [[1,0],[0,1],[0,0]]],
 ["Ex 3.20(i) G",                3, 2, [[0,2,[1,0]],[1,2,[0,1]]],                  [[1,0],[0,1],[0,0]]],
 ["Phi11(1^6)",                  3, 3, [[0,1,[1,0,0]],[0,2,[0,1,0]],[1,2,[0,0,1]]], [[0,0,0],[0,0,0],[0,0,0]]],
 ["G_cap,2",                     3, 3, [[0,1,[1,0,0]],[0,2,[0,1,0]],[1,2,[0,0,1]]], [[1,0,0],[0,1,0],[0,0,0]]],
 ["G_A",                         3, 3, [[0,1,[1,0,0]],[0,2,[0,1,0]],[1,2,[0,0,1]]], [[0,0,1],[0,-1,0],[1,0,0]]],
 ["G_B",                         3, 3, [[0,1,[1,0,0]],[0,2,[0,1,0]],[1,2,[0,0,1]]], [[1,0,0],[0,1,0],[0,0,2]]],
 ["Q1 (Mazur p^6)",              4, 2, [[0,2,[1,0]],[1,2,[0,-1]],[1,3,[1,0]]],     [[1,0],[0,1],[0,0],[0,0]]],
 ["extraspecial p^(1+4), exp p", 4, 1, [[0,1,[1]],[2,3,[1]]],                      [[0],[0],[0],[0]]],
 ["extraspecial p^(1+4), exp p^2", 4, 1, [[0,1,[1]],[2,3,[1]]],                    [[1],[0],[0],[0]]]
];

# ---- driver: p = 3 all twelve groups; p = 5 the seven groups of order 5^5 ----
for r in NamedList do NamedID(3, r); od;
for r in NamedList{[1, 2, 3, 4, 5, 11, 12]} do NamedID(5, r); od;
