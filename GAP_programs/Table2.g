# ====================================================================================================
# Table 2 -- Special p-groups used in the computational checks: exhaustive scan of the special groups of orders 3^5, 3^6, 5^5
# Packages: GAP 4.16.1 with HAP 1.78 and SmallGrp 1.7.0.
# Run:      gap -A -q Table2.g > Table2.log
# Output:   one line per computation, each starting with a tag (SCAN, DONE); nothing is read from or written to files.
# ====================================================================================================
SizeScreen([100000, 24]);
if LoadPackage("smallgrp") <> true then Error("SmallGrp could not be loaded"); fi;
if LoadPackage("hap", false) <> true then Error("HAP could not be loaded"); fi;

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

# All special p-groups of the SmallGroups library of order n: one line  SCAN|record  per such group.
ScanOrder := function(n)
  local N, i, r;
  N := NrSmallGroups(n);
  for i in [1..N] do
    r := CheckObj(SmallGroup(n, i), n, i);
    if r <> fail then Print("SCAN|", r, "\n"); fi;
  od;
  Print("DONE|", n, "|", N, "\n");
end;

# ---- driver: the orders of the exhaustive families ----
for n in [243, 729, 3125] do ScanOrder(n); od;
