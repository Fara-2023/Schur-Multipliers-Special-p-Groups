# ====================================================================================================
# Table 6 -- Complete set of computed Schur covers of order-3^5 special groups, including the IDs of the covers when identified
# Packages: GAP 4.16.1 with Polycyclic 2.18, HAP 1.78, SmallGrp 1.7.0, ANUPQ 3.3.3 and AutPGrp 1.12.0.
# Run:      gap -A -q Table6.g > Table6.log
# Output:   one line per computation, each starting with a tag (POLYCYCLIC_COVER_RESULT, COVER_ID, COVER, COVER_IDENT); nothing is read from or written to files.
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

# ---- Part A: Schur cover H of SmallGroup(n,i) through Polycyclic ----
# (e, k, sigma) are the predicted parameters: |M(G)| = p^e, k = C(d,2) - rho, |M(G)^p| = p^sigma.
# The program checks  |gamma_3(H)| = p^(e-k),  |M^p| = p^sigma  and  M^p <= gamma_3(H)  for the computed cover.
RunPolyCover := function(n, i, p, e, k, sigma)
  local G, iso, Pc, Hdirect, epi, H, M, lcs, gamma3, Mp, result, t0,
        checkGamma, checkMp, checkContainment;

  G := SmallGroup(n, i);
  if not IsSpecialPGroupX(G) then
    Error("Input is not special: ", [n, i]);
  fi;

  # Polycyclic's SchurCover method takes a pcp group.
  iso := IsomorphismPcpGroup(G);
  Pc := Image(iso);
  if not IsPcpGroup(Pc) then
    Error("IsomorphismPcpGroup did not return a pcp group");
  fi;

  t0 := Runtime();
  Hdirect := SchurCover(Pc);
  epi := EpimorphismSchurCover(Pc);
  H := Source(epi);
  M := Kernel(epi);

  # In a class-two quotient, gamma_3(H) is contained in the multiplier.
  lcs := LowerCentralSeries(H);
  if Length(lcs) >= 3 then
    gamma3 := lcs[3];
  else
    gamma3 := TrivialSubgroup(H);
  fi;
  Mp := Agemo(M, p);

  checkGamma := Size(gamma3) = p^(e-k);
  checkMp := Size(Mp) = p^sigma;
  checkContainment := IsSubgroup(gamma3, Mp);
  result := rec(
    order := n,
    id := i,
    p := p,
    e := e,
    k := k,
    sigma := sigma,
    inputOrder := Size(G),
    pcpOrder := Size(Pc),
    coverOrder := Size(H),
    directSchurCoverOrder := Size(Hdirect),
    directCoverIsEpiSource := IsIdenticalObj(Hdirect, H),
    coverClass := NilpotencyClassOfGroup(H),
    multiplierOrder := Size(M),
    multiplierInvariants := AbelianInvariants(M),
    gamma3Order := Size(gamma3),
    expectedGamma3Order := p^(e-k),
    MpOrder := Size(Mp),
    expectedMpOrder := p^sigma,
    MpContainedInGamma3 := checkContainment,
    gamma3Matches := checkGamma,
    MpOrderMatches := checkMp,
    elapsedMilliseconds := Runtime() - t0
  );

  Print("POLYCYCLIC_COVER_RESULT ", result, "\n");
  if Size(H) <= 2187 and IdGroupsAvailable(Size(H)) then
    Print("COVER_ID|", IdGroup(Image(IsomorphismPcGroup(H))), "\n");
  fi;
  return result;
end;

# the thirteen special groups of order 243 with (library number, e, k, sigma)
for job in [ [37,6,1,0], [38,3,1,0], [39,3,1,0], [40,3,1,0], [41,1,1,0], [42,2,1,0], [43,2,1,1],
             [44,1,1,0], [45,2,1,1], [46,1,1,0], [47,1,1,0], [65,5,5,0], [66,5,5,0] ] do
  RunPolyCover(243, job[1], 3, job[2], job[3], job[4]);
od;

# ---- Part B: the same covers through HAP (EpimorphismSchurCover of the pc group), groups 38..47 ----
# Record  [n, i, |H|, class of H, |M|, |gamma_3(H)|, invariants of M/gamma_3(H), |M^p|, [M^p <= gamma_3(H)], ms]
if LoadPackage("hap", false) <> true then Error("HAP could not be loaded"); fi;
CoverCheck := function(n, i)
  local G, p, cov, H, M, g3, ms, t0, ag, R;
  G := SmallGroup(n, i); p := PrimePGroup(G);
  t0 := Runtime();
  cov := EpimorphismSchurCover(G); H := Source(cov); M := Kernel(cov);
  g3 := LowerCentralSeries(H);
  if Length(g3) >= 4 then g3 := g3[3]; else g3 := TrivialSubgroup(H); fi;
  ag := Agemo(M, p);
  R := [n, i, Size(H), NilpotencyClassOfGroup(H), Size(M), Size(g3),
        AbelianInvariants(FactorGroup(M, g3)), Size(ag), 0, Runtime() - t0];
  if IsSubgroup(g3, ag) then R[9] := 1; fi;
  return R;
end;
for i in [38..47] do Print("COVER|", CoverCheck(243, i), "\n"); od;

# ---- Part C: identification of the covers of 42, 43, 45 (order 3^7, where IdGroup is unavailable) ----
# Both covers (Polycyclic and HAP) are converted to pc groups and identified by explicit isomorphism tests.
if LoadPackage("anupq") <> true then Error("ANUPQ could not be loaded"); fi;
if LoadPackage("autpgrp") <> true then Error("AutPGrp could not be loaded"); fi;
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

# Line:  COVER_IDENT|method|library number of G|order of H|N|candidates|ids|filter ms|iso ms
CoverIdentPoly := function(n, i)
  local G, Pc, epi, H, res;
  G := SmallGroup(n, i);
  Pc := Image(IsomorphismPcpGroup(G));
  epi := EpimorphismSchurCover(Pc);
  H := Image(IsomorphismPcGroup(Source(epi)));   # SmallGrp / ANUPQ need a pc group; the cover itself is unchanged up to isomorphism
  res := IdentLib(H);
  Print("COVER_IDENT|poly|", i, "|", Size(H), "|", res.N, "|", res.ncand, "|", res.ids, "|", res.filter_ms, "|", res.iso_ms, "\n");
end;
CoverIdentHap := function(n, i)
  local G, cov, H, res;
  G := SmallGroup(n, i);
  cov := EpimorphismSchurCover(G);
  H := Image(IsomorphismPcGroup(Source(cov)));
  res := IdentLib(H);
  Print("COVER_IDENT|hap|", i, "|", Size(H), "|", res.N, "|", res.ncand, "|", res.ids, "|", res.filter_ms, "|", res.iso_ms, "\n");
end;
for i in [42, 43, 45] do CoverIdentPoly(243, i); od;
for i in [42, 43, 45] do CoverIdentHap(243, i); od;
