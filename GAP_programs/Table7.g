# ====================================================================================================
# Table 7 -- Schur covers of five named special groups of order 5^6 (GAP and Polycyclic 2.18), input-group IDs established by ANUPQ
# Packages: GAP 4.16.1 with Polycyclic 2.18, SmallGrp 1.7.0, ANUPQ 3.3.3 and AutPGrp 1.12.0.
# Run:      gap -A -q Table7.g > Table7.log
# Output:   one line per computation, each starting with a tag (NAMED_POLYCYCLIC_COVER_RESULT, NAMEDID, Q1ISO); nothing is read from or written to files.
# ====================================================================================================
SizeScreen([100000, 24]);
if LoadPackage("smallgrp") <> true then Error("SmallGrp could not be loaded"); fi;
if LoadPackage("polycyclic") <> true then Error("Polycyclic could not be loaded"); fi;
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

# The five named groups of order 5^6 (name, d, rho, beta, f); coordinates are exponents of w_1..w_rho (-1 = 4 mod 5).
NamedList := [
 ["Phi11(1^6)",                  3, 3, [[0,1,[1,0,0]],[0,2,[0,1,0]],[1,2,[0,0,1]]], [[0,0,0],[0,0,0],[0,0,0]]],
 ["G_cap,2",                     3, 3, [[0,1,[1,0,0]],[0,2,[0,1,0]],[1,2,[0,0,1]]], [[1,0,0],[0,1,0],[0,0,0]]],
 ["G_A",                         3, 3, [[0,1,[1,0,0]],[0,2,[0,1,0]],[1,2,[0,0,1]]], [[0,0,1],[0,-1,0],[1,0,0]]],
 ["G_B",                         3, 3, [[0,1,[1,0,0]],[0,2,[0,1,0]],[1,2,[0,0,1]]], [[1,0,0],[0,1,0],[0,0,2]]],
 ["Q1 (Mazur p^6)",              4, 2, [[0,2,[1,0]],[1,2,[0,-1]],[1,3,[1,0]]],     [[1,0],[0,1],[0,0],[0,0]]]
];

# ---- Part A: Schur cover of a named group of order 5^6 through Polycyclic ----
# k = C(d,2) - rho;  e, sigma with |M(G)| = 5^e, |M(G)^5| = 5^sigma are computed here, and the checks
# |gamma_3(H)| = 5^(e-k) and M^5 <= gamma_3(H) are evaluated for the computed cover.
RunNamedPolycyclicCover := function(row)
  local G, D, Z, F, special, d, rho, k, iso, Pc, Hdirect, epi, H, M,
        lcs, gamma3, Mp, e, sigma, expectedGamma3, expectedMp, result, t0;
  G := GroupFromBetaF(5, row[2], row[3], row[4], row[5]);
  if Size(G) <> 5^6 then Error("Unexpected group order for ", row[1], ": ", Size(G)); fi;
  D := DerivedSubgroup(G); Z := Centre(G); F := FrattiniSubgroup(G);
  special := (Z = D and D = F and IsElementaryAbelian(D));
  d := row[2]; rho := row[3]; k := Binomial(d, 2) - rho;
  iso := IsomorphismPcpGroup(G);
  Pc := Image(iso);
  t0 := Runtime();
  Hdirect := SchurCover(Pc);
  epi := EpimorphismSchurCover(Pc);
  H := Source(epi);
  M := Kernel(epi);
  lcs := LowerCentralSeries(H);
  if Length(lcs) >= 3 then gamma3 := lcs[3];
  else gamma3 := TrivialSubgroup(H); fi;
  Mp := Agemo(M, 5);
  e := 0; while 5^e < Size(M) do e := e + 1; od;
  if 5^e <> Size(M) then Error("Multiplier order is not a power of 5 for ", row[1]); fi;
  sigma := 0; while 5^sigma < Size(Mp) do sigma := sigma + 1; od;
  if 5^sigma <> Size(Mp) then Error("M^5 order is not a power of 5 for ", row[1]); fi;
  expectedGamma3 := 5^(e-k); expectedMp := 5^sigma;
  result := rec(
    name := row[1], prime := 5, groupOrder := Size(G),
    specialInput := special, d := d, rho := rho, k := k,
    pcpOrder := Size(Pc), coverOrder := Size(H),
    directSchurCoverOrder := Size(Hdirect),
    directCoverIsEpiSource := IsIdenticalObj(Hdirect, H),
    coverClass := NilpotencyClassOfGroup(H),
    multiplierOrder := Size(M),
    multiplierInvariants := AbelianInvariants(M),
    gamma3Order := Size(gamma3), MpOrder := Size(Mp),
    e := e, sigma := sigma,
    expectedGamma3Order := expectedGamma3, expectedMpOrder := expectedMp,
    gamma3Matches := Size(gamma3) = expectedGamma3,
    MpOrderMatches := Size(Mp) = expectedMp,
    MpContainedInGamma3 := IsSubgroup(gamma3, Mp),
    elapsedMilliseconds := Runtime() - t0
  );
  Print("NAMED_POLYCYCLIC_COVER_RESULT ", result, "\n");
  return result;
end;
for row in NamedList do RunNamedPolycyclicCover(row); od;

# ---- Part B: identification of the input groups Phi11(1^6), G_cap,2, G_A, G_B by ANUPQ ----
for row in NamedList{[1, 2, 3, 4]} do NamedID(5, row); od;

# ---- Part C: Q1 is isomorphic to SmallGroup(5^6, 267) -- direct search for an explicit isomorphism ----
# Both groups are special of order 5^6 with d = 4, rho = 2.  A homomorphism G0 -> H sending the generators x_i to
# a_i in H/Phi(H) (lifted to H) exists iff  beta_H(a_i,a_j) = B beta_G0(e_i,e_j)  and  f_H(a_i) = B f_G0(e_i)  for some B in GL(2,5);
# all pairs (B, a) are enumerated, the first solution is turned into GroupHomomorphismByImages and tested for bijectivity.
# As a negative control the same search is run against SmallGroup(5^6, 266).
Q1Isomorphism := function(Q1row)
  local p, d, rho, wall, T00, G0, H, S0, T0, T1, res, res1, t0, tt, hom, HData, SearchIsoAB;
  p := 5; d := Q1row[2]; rho := Q1row[3];
  wall := function() return NanosecondsSinceEpoch() / 10^9; end;
  T00 := wall();
  G0 := GroupFromBetaF(p, Q1row[2], Q1row[3], Q1row[4], Q1row[5]);
  Print("Q1ISO|G0 = GroupFromBetaF|order|", Size(G0), "|exponent|", Exponent(G0), "|nilpotency class|", NilpotencyClassOfGroup(G0), "\n");

  HData := function(H)
    local Phi, gs, pw, bh, fh, ok;
    Phi := FrattiniSubgroup(H); gs := MinimalGeneratingSet(H); pw := Pcgs(Phi);
    ok := Size(H) = p^6 and Size(Phi) = p^rho and IsElementaryAbelian(Phi) and IsSubgroup(Centre(H), Phi) and Length(gs) = d;
    if not ok then return fail; fi;
    bh := List([1..d], k -> List([1..d], l -> ExponentsOfPcElement(pw, Comm(gs[k], gs[l])) * One(GF(p))));
    fh := List([1..d], k -> ExponentsOfPcElement(pw, gs[k]^p) * One(GF(p)));
    return rec(H := H, gs := gs, pw := pw, bh := bh, fh := fh);
  end;

  # exhaustive search: all (B, a_1..a_4) with  beta_T(a_i,a_j) = B beta_S(e_i,e_j),  f_T(a_i) = B f_S(e_i)
  SearchIsoAB := function(S, T, countall)
    local F5, V, betaT, fT, B, imgB, tf, tb, cand, a, a0, a1, a2, a3, found, count, nB, i, j;
    F5 := GF(p); V := Elements(F5^d);
    betaT := function(u, v) local x, k, l; x := Zero(F5^rho);
      for k in [1..d-1] do for l in [k+1..d] do x := x + (u[k]*v[l] - u[l]*v[k]) * T.bh[k][l]; od; od; return x; end;
    fT := function(u) local x, k; x := Zero(F5^rho); for k in [1..d] do x := x + u[k] * T.fh[k]; od; return x; end;
    found := fail; count := 0; nB := 0;
    for B in GL(rho, p) do
      nB := nB + 1;
      imgB := c -> c[1] * B[1] + c[2] * B[2];
      tf := List([1..d], i -> imgB(S.fh[i]));
      tb := List([1..d], i -> List([1..d], j -> imgB(S.bh[i][j])));
      cand := List([1..d], i -> Filtered(V, a -> fT(a) = tf[i]));
      for a0 in cand[1] do for a1 in cand[2] do
        if betaT(a0, a1) = tb[1][2] then
          for a2 in cand[3] do
            if betaT(a0, a2) = tb[1][3] and betaT(a1, a2) = tb[2][3] then
              for a3 in cand[4] do
                if betaT(a0, a3) = tb[1][4] and betaT(a1, a3) = tb[2][4] and betaT(a2, a3) = tb[3][4] and RankMat([a0, a1, a2, a3]) = d then
                  count := count + 1;
                  if found = fail then found := rec(B := B, a := [a0, a1, a2, a3]); fi;
                  if not countall then return rec(sol := found, count := count, nB := nB); fi;
                fi;
              od;
            fi;
          od;
        fi;
      od; od;
    od;
    return rec(sol := found, count := count, nB := nB);
  end;

  H := SmallGroup(15625, 267);
  S0 := HData(G0); T0 := HData(H);
  Print("Q1ISO|data extracted|source ok|", S0 <> fail, "|target ok|", T0 <> fail, "\n");
  t0 := wall();
  res := SearchIsoAB(S0, T0, true);
  Print("Q1ISO|exhaustive search|solutions (A,B)|", res.count, "|matrices B tried|", res.nB, "|wall_s|", Float(wall() - t0), "\n");
  if res.sol <> fail then
    tt := List(res.sol.a, a -> Product([1..d], k -> T0.gs[k]^IntFFE(a[k])));
    hom := GroupHomomorphismByImages(G0, H, S0.gs, tt);
    Print("Q1ISO|GroupHomomorphismByImages(G0, H, minimal generators, images) accepted by GAP|", hom <> fail, "\n");
    if hom <> fail then
      Print("Q1ISO|injective|", IsInjective(hom), "|surjective|", IsSurjective(hom), "|bijective|", IsBijective(hom), "\n");
      Print("Q1ISO|RESULT|Q1 is isomorphic to SmallGroup(15625,267)|", IsBijective(hom), "\n");
    fi;
  fi;
  # negative control: same code against SmallGroup(15625,266)
  T1 := HData(SmallGroup(15625, 266));
  t0 := wall();
  res1 := SearchIsoAB(S0, T1, true);
  Print("Q1ISO|NEGATIVE CONTROL SmallGroup(15625,266)|solutions (A,B)|", res1.count, "|wall_s|", Float(wall() - t0), "\n");
  Print("Q1ISO|total wall_s|", Float(wall() - T00), "\n");
end;
Q1Isomorphism(NamedList[5]);
