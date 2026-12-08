# ====================================================================================================
# Table 5 -- Named computations outside the three exhaustive families (p = 3: order 3^7; p = 7: order 7^5)
# Packages: GAP 4.16.1 with HAP 1.78, SmallGrp 1.7.0, ANUPQ 3.3.3 and AutPGrp 1.12.0.
# Run:      gap -A -q Table5.g > Table5.log
# Output:   one line per computation, each starting with a tag (NAMED, NAMEDID); nothing is read from or written to files.
# ====================================================================================================
SizeScreen([100000, 24]);
if LoadPackage("smallgrp") <> true then Error("SmallGrp could not be loaded"); fi;
if LoadPackage("hap", false) <> true then Error("HAP could not be loaded"); fi;
if LoadPackage("anupq") <> true then Error("ANUPQ could not be loaded"); fi;
if LoadPackage("autpgrp") <> true then Error("AutPGrp could not be loaded"); fi;

# Special p-group in the sense of the paper: non-abelian, Z(G) = G' = Phi(G) elementary abelian.
IsSpecialPGroupX := function(G)
  local Z, D, F;
  if not IsPGroup(G) or IsAbelian(G) then return false; fi;
  Z := Centre(G); D := DerivedSubgroup(G); F := FrattiniSubgroup(G);
  return Z = D and D = F and IsElementaryAbelian(D);
end;

# Extract (p, d, rho, beta, f):  G/G' = <x_1..x_d>, G' = <w_1..w_rho> (F_p-bases);
# beta = list of [i-1, j-1, coordinates of [x_i,x_j] in the w-basis] (i<j);  f = coordinates of x_i^p.
ExtractBetaF := function(G)
  local p, x, d, pw, rho, beta, f, i, j;
  p := PrimePGroup(G);
  x := MinimalGeneratingSet(G); d := Length(x);
  pw := Pcgs(DerivedSubgroup(G)); rho := Length(pw);
  beta := []; f := [];
  for i in [1..d] do
    Add(f, ExponentsOfPcElement(pw, x[i]^p));
    for j in [i+1..d] do
      Add(beta, [i-1, j-1, ExponentsOfPcElement(pw, Comm(x[i],x[j]))]);
    od;
  od;
  return [p, d, rho, beta, f];
end;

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

# Exterior square, Schur multiplier and epicentre of a special p-group G (HAP).
# One record  [n, i, p, d, rho, beta, f, M(G), |Z*(G)|, |G^p|, |Z*(G) meet G^p|, [Z*(G) <= G^p], G^G, [G^G abelian], ms, ms, ms]
# where M(G) and G^G are given by abelian invariants, [.] is 1 (true) or 0 (false), and the last three entries are
# the running times in ms for M(G), for Z*(G) and G^p, and for G^G.
CheckObj := function(G, n, i)
  local p, ex, mi, t0, ms, epi, ag, ints, ext, extInv, extAb, R;
  if not IsSpecialPGroupX(G) then return fail; fi;
  p := PrimePGroup(G);
  ms := [0, 0, 0];
  t0 := Runtime(); ext := NonabelianExteriorSquare(G);
  extInv := AbelianInvariants(ext);
  ms[3] := Runtime()-t0;
  ex := ExtractBetaF(G);
  t0 := Runtime(); mi := AbelianInvariantsMultiplier(G); ms[1] := Runtime()-t0;
  # G^G is abelian iff its abelianization has the full order |G'| * |M(G)| (central extension M(G) -> G^G -> G')
  if Product(extInv) = Size(DerivedSubgroup(G)) * Product(mi) then extAb := 1; else extAb := 0; fi;
  t0 := Runtime(); epi := EpiCentre(G); ag := Agemo(G, p);
  ints := Intersection(epi, ag); ms[2] := Runtime()-t0;
  R := [n, i, ex[1], ex[2], ex[3], ex[4], ex[5], mi, Size(epi), Size(ag), Size(ints), 0,
        extInv, extAb, ms[1], ms[2], ms[3]];
  if IsSubgroup(ag, epi) then R[12] := 1; fi;
  return R;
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

# One named group r = [name, d, rho, beta, f] for the prime p, checked with CheckObj (HAP); IdGroup only where the library supports it.
# Line:  NAMED|p|[name, IdGroup or [], record of CheckObj]
RunNamedOne := function(p, r)
  local G, R, idg;
  G := GroupFromBetaF(p, r[2], r[3], r[4], r[5]);
  idg := [];
  if (p <= 5 and Size(G) <= p^5) or (p = 3 and Size(G) <= 3^6) then idg := IdGroup(G); fi;   # IdGroup is not implemented for 7^5
  R := CheckObj(G, Size(G), 0);
  Print("NAMED|", p, "|", [r[1], idg, R], "\n");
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

# Named groups (name, d, rho, beta, f).  The two order-p^7 presentations have [x_i,x_4] = z_i (i = 1,2,3) and all other
# commutators trivial (k = 3, epsilon = 1); the second one has in addition x_1^p = z_1.
NamedList := [
 ["Phi4(221)b",                  3, 2, [[0,2,[1,0]],[1,2,[0,1]]],                  [[0,0],[1,0],[0,1]]],
 ["P2 (Mazur)",                  3, 2, [[0,2,[0,1]],[1,2,[1,0]]],                  [[1,0],[0,1],[0,0]]],
 ["X_exp_p  ([x_i,x_4]=z_i, exp p)", 4, 3, [[0,3,[1,0,0]],[1,3,[0,1,0]],[2,3,[0,0,1]]], [[0,0,0],[0,0,0],[0,0,0],[0,0,0]]],
 ["X_pow    ([x_i,x_4]=z_i, x_1^p=z_1)", 4, 3, [[0,3,[1,0,0]],[1,3,[0,1,0]],[2,3,[0,0,1]]], [[1,0,0],[0,0,0],[0,0,0],[0,0,0]]]
];

# ---- driver: p = 3 the two groups of order 3^7, p = 7 the groups Phi4(221)b and P2 of order 7^5 ----
for r in NamedList{[3, 4]} do RunNamedOne(3, r); NamedID(3, r); od;
for r in NamedList{[1, 2]} do RunNamedOne(7, r); NamedID(7, r); od;
