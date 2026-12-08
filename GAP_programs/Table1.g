# ====================================================================================================
# Table 1 -- Examples illustrating Theorem 1.1 (p >= 5): Phi11(1^6), Phi4(1^5), Phi4(221)b, R and Q1 for p = 5, 7
# Packages: GAP 4.16.1 with Polycyclic 2.18 and SmallGrp 1.7.0.
# Run:      gap -A -q Table1.g > Table1.log
# Output:   one line per computation, each starting with a tag (NAMED, R_BETAF, R_COVER); nothing is read from or written to files.
# ====================================================================================================
SizeScreen([100000, 24]);
if LoadPackage("smallgrp") <> true then Error("SmallGrp could not be loaded"); fi;
if LoadPackage("polycyclic") <> true then Error("Polycyclic could not be loaded"); fi;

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

# The four named groups of order p^5 and p^6 (name, d, rho, beta, f); the order-p^7 group R is built in RunR below.
NamedList := [
 ["Phi11(1^6)",                  3, 3, [[0,1,[1,0,0]],[0,2,[0,1,0]],[1,2,[0,0,1]]], [[0,0,0],[0,0,0],[0,0,0]]],
 ["Phi4(1^5)",                   3, 2, [[0,2,[1,0]],[1,2,[0,1]]],                  [[0,0],[0,0],[0,0]]],
 ["Phi4(221)b",                  3, 2, [[0,2,[1,0]],[1,2,[0,1]]],                  [[0,0],[1,0],[0,1]]],
 ["Q1 (Mazur p^6)",              4, 2, [[0,2,[1,0]],[1,2,[0,-1]],[1,3,[1,0]]],     [[1,0],[0,1],[0,0],[0,0]]]
];

# Polycyclic: non-abelian exterior square, Schur cover and epicentre of a named group G (given as a pcp group).
# Line:  NAMED|p|[name, IdGroup or [], record]   -- the record has the same layout as in Table 3.
EquivRecord := function(p, r)
  local G, idg, iso, Pc, t0, ms, epi, H, M, mi, Zs, Zs_in_G, ag, ints, ext, extInv, extAb, ex, R, flag;
  G := GroupFromBetaF(p, r[2], r[3], r[4], r[5]);
  idg := [];
  if (p <= 5 and Size(G) <= p^5) or (p = 3 and Size(G) <= 3^6) then idg := IdGroup(G); fi;
  if not IsSpecialPGroupX(G) then return fail; fi;
  ex := ExtractBetaF(G);
  iso := IsomorphismPcpGroup(G); Pc := Image(iso);
  ms := [0, 0, 0];
  t0 := Runtime(); ext := NonAbelianExteriorSquare(Pc); extInv := AbelianInvariants(ext); ms[3] := Runtime() - t0;
  t0 := Runtime(); epi := EpimorphismSchurCover(Pc); H := Source(epi); M := Kernel(epi); mi := AbelianInvariants(M); ms[1] := Runtime() - t0;
  t0 := Runtime();
  Zs := Image(epi, Centre(H));                       # epicentre Z*(G), a subgroup of Pc
  Zs_in_G := PreImage(iso, Zs);                      # the same subgroup inside the pc group G
  ag := Agemo(G, p);
  ints := Intersection(Zs_in_G, ag); ms[2] := Runtime() - t0;
  if Product(extInv) = Size(DerivedSubgroup(G)) * Product(mi) then extAb := 1; else extAb := 0; fi;
  flag := 0; if IsSubgroup(ag, Zs_in_G) then flag := 1; fi;
  R := [Size(G), 0, ex[1], ex[2], ex[3], ex[4], ex[5], mi, Size(Zs_in_G), Size(ag), Size(ints), flag, extInv, extAb, ms[1], ms[2], ms[3]];
  return [r[1], idg, R];
end;

# Mazur's group R of order p^7 (d = 5, rho = 2; [g,c1] = z1 = g^p, [h,c1] = z2^(-1), [h,c2] = z1, [g,c3] = z2 = h^p):
# Schur cover H via Polycyclic, M(G) = kernel of the covering map, gamma_3(H) and M(G)^p.
RunR := function(p)
  local G, iso, Pc, epi, H, M, lcs, g3, Mp, t0, k;
  G := GroupFromBetaF(p, 5, 2, [[0,2,[1,0]],[1,2,[0,p-1]],[1,3,[1,0]],[0,4,[0,1]]], [[1,0],[0,1],[0,0],[0,0],[0,0]]);
  if Size(G) <> p^7 then Error("unexpected order ", Size(G)); fi;
  Print("R_BETAF|", ExtractBetaF(G), "\n");
  k := Binomial(5,2) - 2;
  iso := IsomorphismPcpGroup(G); Pc := Image(iso);
  t0 := Runtime();
  epi := EpimorphismSchurCover(Pc); H := Source(epi); M := Kernel(epi);
  lcs := LowerCentralSeries(H); if Length(lcs) >= 3 then g3 := lcs[3]; else g3 := TrivialSubgroup(H); fi;
  Mp := Agemo(M, p);
  Print("R_COVER|p=", p, "|order(G)=", Size(G), "|exp(G)=", Exponent(G), "|k=", k, "|M(G)_invariants=", AbelianInvariants(M),
        "|log_p|M|=", Length(Factors(Size(M))), "|cl(H)=", NilpotencyClassOfGroup(H), "|log_p|gamma3(H)|=", Length(Factors(Size(g3))),
        "|log_p|M^p|=", Length(Factors(Size(Mp))), "|M^p<=gamma3=", IsSubgroup(g3, Mp), "|ms=", Runtime() - t0, "\n");
end;

# ---- driver ----
for p in [5, 7] do
  for r in NamedList do
    R := EquivRecord(p, r);
    if R = fail then Error("input is not a special p-group: ", r[1]); fi;
    Print("NAMED|", p, "|", R, "\n");
  od;
  RunR(p);
od;
