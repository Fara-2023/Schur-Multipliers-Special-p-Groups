# ====================================================================================================
# Table 3 -- Combined multiplier, tensor-square and capability-related data for all 79 special groups (orders 3^5, 3^6, 5^5)
# Packages: GAP 4.16.1 with HAP 1.78, Polycyclic 2.18 and SmallGrp 1.7.0.
# Run:      gap -A -q Table3.g > Table3.log
# Output:   one line per computation, each starting with a tag (SCAN, DONE, TENSOR_RESULT, TENSOR_INVARIANTS, J2_INVARIANTS, RECID); nothing is read from or written to files.
# ====================================================================================================
SizeScreen([100000, 24]);
if LoadPackage("smallgrp") <> true then Error("SmallGrp could not be loaded"); fi;
if LoadPackage("polycyclic") <> true then Error("Polycyclic could not be loaded"); fi;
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

# ---- direct tensor-square computation for one special group (Polycyclic) ----
# Besides the invariants of the non-abelian tensor square G (x) G, the kernel J_2(G) of the commutator map
# G (x) G -> G' is computed (J20 = Kernel(TensorMap0 * GammaMap0)).
# For order 5^5 the group is rebuilt from the (beta,f)-data  [id, d, rho, beta, f]  below, instead of SmallGroup(3125,id);
# the RECID lines at the end check that the rebuilt groups are the library groups with these numbers.
Tensor5Data := [
  [ 45, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[0,0],[0,0]] ],
  [ 46, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[1,0],[0,0],[0,0]] ],
  [ 47, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[1,0],[0,0]] ],
  [ 48, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[0,0],[1,0]] ],
  [ 49, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,1],[1,0],[0,0]] ],
  [ 50, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,1],[0,0],[1,0]] ],
  [ 51, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[0,1],[1,0]] ],
  [ 52, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[1,1],[1,0]] ],
  [ 53, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[2,1],[1,0]] ],
  [ 54, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[0,1],[2,0]] ],
  [ 55, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[1,1],[2,0]] ],
  [ 56, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[2,1],[2,0]] ],
  [ 57, 3, 2, [[0,1,[4,0]],[0,2,[0,4]],[1,2,[0,0]]], [[0,0],[1,0],[0,1]] ],
  [ 75, 4, 1, [[0,1,[4]],[0,2,[0]],[0,3,[4]],[1,2,[4]],[1,3,[0]],[2,3,[0]]], [[0],[0],[0],[0]] ],
  [ 76, 4, 1, [[0,1,[4]],[0,2,[0]],[0,3,[4]],[1,2,[4]],[1,3,[0]],[2,3,[0]]], [[1],[0],[0],[0]] ]
];

TensorSquare := function(n0, id0)
  local G, row0, p0, special0, d0, rho0, iso0, Pc0, t0, TensorMap0, Tensor0, GammaMap0, J20, inv0, j2inv0, runtime0;
  if n0 = 3125 then
    row0 := First(Tensor5Data, r -> r[1] = id0);
    if row0 = fail then Error("No stored (beta,f) record for order-5^5 ID ", id0); fi;
    G := GroupFromBetaF(5, row0[2], row0[3], row0[4], row0[5]);
    if Size(G) <> n0 then Error("Reconstructed group has wrong order: ", Size(G)); fi;
  else
    G := SmallGroup(n0, id0);
  fi;
  p0 := PrimePGroup(G);
  special0 := IsSpecialPGroupX(G);
  d0 := Length(MinimalGeneratingSet(G));
  rho0 := Length(AbelianInvariants(DerivedSubgroup(G)));
  iso0 := IsomorphismPcpGroup(G);
  Pc0 := Image(iso0);
  t0 := Runtime();
  TensorMap0 := NonAbelianTensorSquareEpimorphism(Pc0);
  Tensor0 := Source(TensorMap0);
  GammaMap0 := Range(TensorMap0)!.epimorphism;
  J20 := Kernel(TensorMap0 * GammaMap0);
  inv0 := AbelianInvariants(Tensor0);
  j2inv0 := AbelianInvariants(J20);
  runtime0 := Runtime() - t0;
  Print("TENSOR_RESULT|", n0, "|", id0, "|", Size(G), "|", Size(Pc0),
        "|", p0, "|", special0, "|", Exponent(G), "|", Size(Tensor0),
        "|", IsAbelian(Tensor0), "|", Size(DerivedSubgroup(G)),
        "|", d0, "|", rho0, "|", Size(J20), "|", IsElementaryAbelian(J20),
        "|", runtime0, "\n");
  Print("TENSOR_INVARIANTS|", inv0, "\n");
  Print("J2_INVARIANTS|", j2inv0, "\n");
end;

# ---- driver ----
for n in [243, 729, 3125] do ScanOrder(n); od;
for job in [ [243, Concatenation([37..47], [65, 66])], [729, Concatenation([122..137], [440..474])],
             [3125, Concatenation([45..57], [75, 76])] ] do
  for i in job[2] do TensorSquare(job[1], i); od;
od;
for row in Tensor5Data do
  G := GroupFromBetaF(5, row[2], row[3], row[4], row[5]);
  Print("RECID|", 3125, "|", row[1], "|", Size(G), "|", IdGroup(G), "\n");
od;
