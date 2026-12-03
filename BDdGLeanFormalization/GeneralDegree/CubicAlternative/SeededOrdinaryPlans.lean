module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SeedCover
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryPilots
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open PacketData

@[expose] public section
set_option maxRecDepth 65536

/-- The numerical premises are exactly the archived matrix ranks at the
listed registry indices. -/
def SeedsOK (ids : List ℕ) : Prop := ∀ i : Fin 54, i.val ∈ ids → SeedRankOK i

/-- Add ordinary cofactor slots to a proved independent cubic prefix. -/
theorem ordinary_append_cofactors {K : Type*} [Field K] [CharZero K] {n a c b : ℕ}
    (hn : 6 ≤ n) (prefixRank : OrdinaryCubicIndependent K n a c 0)
    (cut : b = 0 ∨ ordinaryCubicNominal n a c 0+(b-1)*4+(3*n-8)*3 < n.choose 3) :
    OrdinaryCubicIndependent K n a c b := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := Fin n → K
  let E := (Fin 0 → K) × H
  have hH : finrank K H = n := finrank_coord K _
  have hE : finrank K E = n := by simp [E,Module.finrank_prod,hH]
  let e : H ≃ₗ[K] E := LinearEquiv.ofFinrankEq _ _ (hH.trans hE.symm)
  have hp := prefixRank.map_equiv e
  rw [Submodule.map_bot] at hp
  have hcut : b = 0 ∨ ordinaryCubicNominal n a c 0+(b-1)*4+(3*finrank K E-8)*3 <
      (finrank K E).choose 3 := by rwa [hE]
  have hout := cubic_fixed_background_extension (⊥ : Submodule K (⋀[K]^3 E))
    (fun _ => bot_le) (by
      intro he
      have hf := congrArg (fun Q : Submodule K (⋀[K]^3 E) => finrank K Q) he
      rw [finrank_bot,finrank_top,exteriorPower.finrank_eq,hE] at hf
      exact (Nat.ne_of_gt (Nat.choose_pos (by omega))) hf.symm)
    (show 6 ≤ finrank K E by omega) (show 4 ≤ finrank K H by omega) hp hcut
  have hback := hout.map_equiv e.symm
  rw [Submodule.map_bot] at hback
  simpa only [OrdinaryCubicIndependent,ordinaryCubicNominal,Nat.mul_zero,Nat.add_zero] using hback

/-- Independently certify the ordinary mixed prefix and the recorded
cofactor extension from the dimensional margins. -/
def ordinaryMixedPrefixCheck (p : PlanLiteral) : Bool :=
  let z := p.spec
  let D := 3*z.n-8
  let A := z.n-2
  let N := Nat.fast_choose z.n 3
  let R := ordinaryCubicNominal z.n z.a z.c 0
  decide (p.rule = .prefix ∧ p.base = .mixed ∧ p.seed = none ∧ p.child = none ∧
    z.groups = [] ∧ 10 ≤ z.n ∧ p.H = z.n ∧ p.t = z.a ∧ p.used = R ∧
    z.a*D ≤ N ∧ (z.c = 0 ∨ R+D*(A-1) < N) ∧
    (z.b = 0 ∧ p.extension = [] ∨
      0 < z.b ∧ R+4*z.b+3*D < N ∧
      p.extension = [[4,z.b,R+4*z.b,D,N-(R+4*z.b+3*D)]]))

theorem ordinary_mixed_prefix_check_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {p : PlanLiteral}
    (checked : ordinaryMixedPrefixCheck p = true) :
    OrdinaryCubicIndependent K p.spec.n p.spec.a p.spec.c p.spec.b := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [ordinaryMixedPrefixCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at checked
  obtain ⟨_,_,_,_,_,hn,_,_,_,ht,hcones,hcofactors⟩ := checked
  have hT : OrdinaryCubicIndependent K p.spec.n p.spec.a 0 0 :=
    ordinary_cubic_prefix_of_computations hc hn (by simpa using ht) (Or.inl rfl)
  have hC : OrdinaryCubicIndependent K p.spec.n p.spec.a p.spec.c 0 := by
    change CubicMixedRank _ _ _ _ (ordinaryCubicNominal p.spec.n p.spec.a p.spec.c 0)
    rw [ordinaryCubicNominal, Nat.mul_zero, Nat.add_zero]
    apply ordinary_cubic_append_cones (by omega) (R := p.spec.a*(3*p.spec.n-8))
      (by simpa only [OrdinaryCubicIndependent,ordinaryCubicNominal,Nat.zero_mul,Nat.mul_zero,
        Nat.add_zero] using hT)
    rcases hcones with he | hmargin
    · exact Or.inl he
    · apply Or.inr
      have h := hmargin
      simp only [ordinaryCubicNominal,Nat.mul_zero,Nat.add_zero] at h
      exact lt_of_le_of_lt (by gcongr; exact Nat.sub_le _ _) h
  apply ordinary_append_cofactors (by omega) hC
  rcases hcofactors with ⟨he,_⟩ | ⟨_,hcut,_⟩
  · exact Or.inl he
  · exact Or.inr (lt_of_le_of_lt (by
      have h := Nat.mul_le_mul_left 4 (Nat.sub_le p.spec.b 1)
      omega) hcut)

/-- The sharper ordinary prefix uses the last insertion cutoff. -/
def sharpMixedPrefixCheck (p : PlanLiteral) : Bool :=
  let z := p.spec
  let D := 3*z.n-8
  let A := z.n-2
  let N := Nat.fast_choose z.n 3
  let R := ordinaryCubicNominal z.n z.a z.c 0
  decide (p.rule = .prefix ∧ p.base = .mixed ∧ p.seed = none ∧ p.child = none ∧
    z.groups = [] ∧ 10 ≤ z.n ∧ p.H = z.n ∧ p.t = z.a ∧ p.used = R ∧
    p.extension = [] ∧ z.a*D ≤ N ∧ (z.c = 0 ∨ z.a*D+(z.c-1)*A+D*(A-1) < N) ∧
    (z.b = 0 ∨ R+(z.b-1)*4+D*3 < N))

theorem sharp_mixed_prefix_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {p : PlanLiteral}
    (checked : sharpMixedPrefixCheck p = true) :
    OrdinaryCubicIndependent K p.spec.n p.spec.a p.spec.c p.spec.b := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [sharpMixedPrefixCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at checked
  obtain ⟨_,_,_,_,_,hn,_,_,_,_,ht,hcones,hcofactors⟩ := checked
  have hT : OrdinaryCubicIndependent K p.spec.n p.spec.a 0 0 :=
    ordinary_cubic_prefix_of_computations hc hn (by simpa using ht) (Or.inl rfl)
  apply ordinary_append_cofactors (by omega) _ hcofactors
  change CubicMixedRank _ _ _ _ (ordinaryCubicNominal p.spec.n p.spec.a p.spec.c 0)
  rw [ordinaryCubicNominal,Nat.mul_zero,Nat.add_zero]
  exact ordinary_cubic_append_cones (by omega) (R := p.spec.a*(3*p.spec.n-8))
    (by simpa [OrdinaryCubicIndependent,ordinaryCubicNominal] using hT) hcones

/-- Exact scalar data for a seed-based ordinary prefix or direct seed cover.
This slice uses the existing cofactor slots for direct seed covers. -/
def ordinarySeedNodeCheck (p : PlanLiteral) (i : Fin 54) : Bool :=
  let z := p.spec
  let s := seedAt i
  let b := if p.rule = .seed then z.b else 0
  let R := ordinaryCubicNominal z.n z.a z.c 0
  let D := 3*z.n-8
  let N := Nat.fast_choose z.n 3
  decide (p.seed = some i.val ∧ p.child = none ∧ z.groups = [] ∧
    6 ≤ s.n ∧ s.n ≤ z.n ∧ s.extraKind = 0 ∧ s.extras.size = 0 ∧
    z.a ≤ s.a ∧ z.a+z.c ≤ s.a+s.c ∧ b ≤ s.b ∧
    (p.rule = .seed ∨ (p.rule = .prefix ∧ p.base = .seed ∧
      p.H = z.n ∧ p.t = z.a ∧ p.used = R ∧
      (z.b = 0 ∧ p.extension = [] ∨
        0 < z.b ∧ R+4*z.b+3*D < N ∧
        p.extension = [[4,z.b,R+4*z.b,D,N-(R+4*z.b+3*D)]]))))

theorem ordinary_seed_node_sound {K : Type*} [Field K] [CharZero K]
    {p : PlanLiteral} {i : Fin 54} (hc : ordinarySeedNodeCheck p i = true) (hs : SeedRankOK i) :
    OrdinaryCubicIndependent K p.spec.n p.spec.a p.spec.c p.spec.b := by
  simp only [ordinarySeedNodeCheck,decide_eq_true_eq] at hc
  obtain ⟨_,_,_,hn,hen,_,he,ha,hac,hb,hmode⟩ := hc
  rcases hmode with hmode | ⟨_,_,_,_,_,hcut⟩
  · exact ordinary_seed_cover_of_rank i hs hn he hen ha hac (by rwa [ite_eq_left hmode] at hb)
  ·
    have hpre := ordinary_seed_cover_of_rank (K := K) i hs hn he hen ha hac (b := 0) (Nat.zero_le _)
    apply ordinary_append_cofactors (by omega) hpre
    rcases hcut with ⟨hz,_⟩ | ⟨hb',hc',_⟩
    · exact Or.inl hz
    · apply Or.inr
      rw [← Nat.choose_eq_fast_choose] at hc'
      omega

namespace OrdinaryArchive

variable (ps : Array PlanLiteral)

/-- An ordinary node uses a proved prefix, a checked seed rule, or
a lower ordinary peel dependency in the same slice. -/
def ordinaryNodeCheck (seedIds : List ℕ) (start j : ℕ) : Bool :=
  if j < ps.size then
    let p := ps[j]!
    match p.seed,p.child with
    | some i,none =>
      if hi : i < 54 then decide (i ∈ seedIds) && ordinarySeedNodeCheck p ⟨i,hi⟩ else false
    | none,some i =>
      if start ≤ i ∧ i < j then ordinaryPeelCheck i j ps[i]! p else false
    | none,none => ordinaryPrefixCheck p || (ordinaryMixedPrefixCheck p || sharpMixedPrefixCheck p)
    | _,_ => false
  else false

theorem ordinary_node_sound_of_child {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {seedIds : List ℕ} (hs : SeedsOK seedIds)
    {start j : ℕ} (checked : ordinaryNodeCheck ps seedIds start j = true)
    (prior : ∀ i, ps[j]!.child = some i → start ≤ i → i < j →
      OrdinaryCubicIndependent K ps[i]!.spec.n ps[i]!.spec.a ps[i]!.spec.c
        ps[i]!.spec.b) :
    OrdinaryCubicIndependent K ps[j]!.spec.n ps[j]!.spec.a ps[j]!.spec.c
      ps[j]!.spec.b := by
  unfold ordinaryNodeCheck at checked
  split at checked
  next hj =>
    dsimp only at checked
    split at checked
    next i hi hj =>
      split at checked
      · rename_i h
        have hval := Bool.and_eq_true_iff.mp checked
        exact ordinary_seed_node_sound hval.2 (hs ⟨i,h⟩ (of_decide_eq_true hval.1))
      · exact False.elim (Bool.noConfusion checked)
    next i hi hj =>
      split at checked
      · rename_i h
        exact ordinaryPeelCheck_sound checked (prior i (by assumption) h.1 h.2)
      · exact False.elim (Bool.noConfusion checked)
    next =>
      rcases Bool.or_eq_true_iff.mp checked with hp | hp
      · exact ordinaryPrefixCheck_sound hc hp
      · rcases Bool.or_eq_true_iff.mp hp with legacy | sharp
        · exact ordinary_mixed_prefix_check_sound hc legacy
        · exact sharp_mixed_prefix_sound hc sharp
    next => exact False.elim (Bool.noConfusion checked)
  next => exact False.elim (Bool.noConfusion checked)

theorem ordinary_node_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {seedIds : List ℕ} (hs : SeedsOK seedIds)
    {start j : ℕ} (checked : ordinaryNodeCheck ps seedIds start j = true)
    (prior : ∀ i, start ≤ i → i < j →
      OrdinaryCubicIndependent K ps[i]!.spec.n ps[i]!.spec.a ps[i]!.spec.c
        ps[i]!.spec.b) :
    OrdinaryCubicIndependent K ps[j]!.spec.n ps[j]!.spec.a ps[j]!.spec.c
      ps[j]!.spec.b :=
  ordinary_node_sound_of_child ps hc hs checked (fun i _ => prior i)

/-- Check one reachable ordinary predecessor chain using only the given seed
ids. The actual child index is also checked by each local peel rule. -/
def ordinaryChainCheck (ids : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, j => ordinaryNodeCheck ps ids 0 j &&
    match ps[j]!.child with
    | none => true
    | some i => ordinaryChainCheck ids fuel i

theorem ordinary_chain_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {ids : List ℕ} (hs : SeedsOK ids) {fuel j : ℕ}
    (checked : ordinaryChainCheck ps ids fuel j = true) :
    OrdinaryCubicIndependent K ps[j]!.spec.n ps[j]!.spec.a ps[j]!.spec.c
      ps[j]!.spec.b := by
  induction fuel generalizing j with
  | zero => exact False.elim (Bool.noConfusion checked)
  | succ fuel ih =>
    simp only [ordinaryChainCheck,Bool.and_eq_true] at checked
    obtain ⟨hl,ht⟩ := checked
    apply ordinary_node_sound_of_child ps hc hs hl
    intro i hchild _ _
    rw [hchild] at ht
    exact ih ht

/-- A checked finite range provides each actual ordinary plan witness by
strong induction on its archived index. -/
theorem ordinary_slice_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {seedIds : List ℕ} (hs : SeedsOK seedIds)
    {start len : ℕ} (checked : (List.range' start len).all (ordinaryNodeCheck ps seedIds start) = true)
    {j : ℕ} (hj : j ∈ List.range' start len) :
    OrdinaryCubicIndependent K ps[j]!.spec.n ps[j]!.spec.a ps[j]!.spec.c
      ps[j]!.spec.b := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    obtain ⟨_,hup⟩ := List.mem_range'_1.mp hj
    apply ordinary_node_sound ps hc hs (List.all_eq_true.mp checked j hj)
    intro i hi hij
    exact ih i hij (List.mem_range'_1.mpr ⟨hi,by omega⟩)

end OrdinaryArchive

abbrev ordinaryNodeCheck := @OrdinaryArchive.ordinaryNodeCheck allPlans
abbrev ordinary_node_sound_of_child := @OrdinaryArchive.ordinary_node_sound_of_child allPlans
abbrev ordinary_node_sound := @OrdinaryArchive.ordinary_node_sound allPlans
abbrev ordinaryChainCheck := @OrdinaryArchive.ordinaryChainCheck allPlans
abbrev ordinary_chain_sound := @OrdinaryArchive.ordinary_chain_sound allPlans
abbrev ordinary_slice_sound := @OrdinaryArchive.ordinary_slice_sound allPlans

def gr4_40SeedIds : List ℕ := [0,1,2,3,5,6,7,8,9,10,11,12,14,15,16,19]

def gr4_40PlanIndices : List ℕ := List.range' 8 70

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem gr4_40_nodes_checked : gr4_40PlanIndices.all (ordinaryNodeCheck gr4_40SeedIds 8) = true := by
  decide +kernel

theorem gr4_40_plans {K : Type*} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK)
    (hs : SeedsOK gr4_40SeedIds) {j : ℕ} (hj : j ∈ gr4_40PlanIndices) :
    OrdinaryCubicIndependent K allPlans[j]!.spec.n allPlans[j]!.spec.a allPlans[j]!.spec.c
      allPlans[j]!.spec.b :=
  ordinary_slice_sound hc hs gr4_40_nodes_checked hj

end
end BDD.GeneralDegree.CubicAlternative
