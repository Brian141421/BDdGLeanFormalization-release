module

public import BDdGLeanFormalization.GeneralDegree.UnitSeedRanks
import Mathlib.Tactic
import BDdGLeanFormalization.PureConeSplit

/-! # Unit configurations with an arbitrary common factor and complement -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- The actual planes, their four exterior ranks and the relation required
to tilt the third plane. The planes have dimension `k+1` and codimension `c`. -/
structure Configuration (K H : Type*) [Field K] [AddCommGroup H] [Module K H]
    (k c : ℕ) where
  planes : Fin 3 → Submodule K H
  degree : ∀ i, finrank K (planes i) = k+1
  ambient : finrank K H = k+1+c
  tangent : finrank K ↥(⨆ i, wedgePiece (planes i) k) = 3*(k+1)*c+2
  cofactor : finrank K ↥(⨆ i, powerPiece (planes i) k) = 3*(k+1)
  radial : finrank K ↥(⨆ i, powerPiece (planes i) (k+1)) = 3
  cone : finrank K ↥(⨆ i, wedgePiece (planes i) (k+1)) = 3*c
  relation : Fin 3 → ⋀[K]^(k+1) H
  relation_mem : ∀ i, relation i ∈ wedgePiece (planes i) k
  relation_sum : ∑ i, relation i = 0
  relation_outside : relation 2 ∉ ⨆ i, powerPiece (planes i) (k+1)

noncomputable def seedConfiguration (K : Type*) [Field K] [CharZero K] :
    Configuration K (Fin 8 → K) 3 4 where
  planes := seedPlane K
  degree := seedPlane_finrank K
  ambient := by rw [Module.finrank_pi, Fintype.card_fin]
  tangent := seed_tangent_rank K
  cofactor := seed_cofactor_rank K
  radial := seed_radial_rank K
  cone := seed_cone_rank K
  relation := seedRelation K
  relation_mem := seedRelation_mem K
  relation_sum := seedRelation_sum K
  relation_outside := seedRelation_outside_radial K

/-- Enlarge the complement by one dimension, keeping all three planes in
the original ambient space. -/
noncomputable def Configuration.addComplement {k c : ℕ} (S : Configuration K H (k+1) c) :
    Configuration K (H × K) (k+1) (c+1) where
  planes i := (S.planes i).map (LinearMap.inl K H K)
  degree i := by
    rw [← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq, S.degree]
  ambient := by rw [Module.finrank_prod, Module.finrank_self, S.ambient]; omega
  tangent := by rw [finrank_wedgePiece_complement, S.tangent, S.cofactor]; ring
  cofactor := (finrank_powerPiece_complement k S.planes).trans S.cofactor
  radial := (finrank_powerPiece_complement (k+1) S.planes).trans S.radial
  cone := by rw [finrank_wedgePiece_complement, S.cone, S.radial]; ring
  relation := (join (k+1)).comp (LinearMap.inl K _ _) ∘ S.relation
  relation_mem i := by
    rw [ordinary_inside_template]
    exact Submodule.mem_map_of_mem ⟨S.relation_mem i, Submodule.zero_mem _⟩
  relation_sum := by rw [Function.comp_def, ← map_sum, S.relation_sum, map_zero]
  relation_outside := by
    simp_rw [powerPiece_inside, ← Submodule.map_iSup]
    rintro ⟨z, ⟨x, hx, rfl⟩, he⟩
    exact S.relation_outside ((LinearMap.inl_injective (join_injective (k+1) he)) ▸ hx)

/-- Enlarge the shared factor by one dimension. The old tangent relation
and the old radial span both embed into the right exterior component. -/
noncomputable def Configuration.addCommonLine {k c : ℕ} (S : Configuration K H k c) :
    Configuration K (H × K) (k+1) c where
  planes i := outside (S.planes i) 0
  degree i := by rw [finrank_outside, S.degree]
  ambient := by rw [Module.finrank_prod, Module.finrank_self, S.ambient]; omega
  tangent := by rw [finrank_wedgePiece_common_line, S.cone, S.tangent]; ring
  cofactor := by rw [finrank_powerPiece_common_line, S.radial, S.cofactor]; ring
  radial := by
    rw [radial_common_line _ S.planes (fun i => (S.degree i).le),
      ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
      PureCone.finrank_trace, PureCone.leftTrace, PureCone.rightTrace,
      Submodule.prod_comap_inl, Submodule.prod_map_snd, finrank_bot, zero_add, S.radial]
  cone := by
    rw [cone_common_line _ S.planes (fun i => (S.degree i).le),
      ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
      PureCone.finrank_trace, PureCone.leftTrace, PureCone.rightTrace,
      Submodule.prod_comap_inl, Submodule.prod_map_snd, finrank_bot, zero_add, S.cone]
  relation := (join (k+1)).comp (LinearMap.inr K _ _) ∘ S.relation
  relation_mem i := by
    rw [ordinary_outside_template]
    exact Submodule.mem_map_of_mem ⟨Submodule.zero_mem _, S.relation_mem i⟩
  relation_sum := by rw [Function.comp_def, ← map_sum, S.relation_sum, map_zero]
  relation_outside := by
    rw [radial_common_line _ S.planes (fun i => (S.degree i).le)]
    rintro ⟨z, hz, he⟩
    exact S.relation_outside ((join_injective (k+1) he ▸ hz).2)

universe u

/-- The ambient space obtained by adjoining `n` successive coordinates. -/
def Coordinates (K H : Type u) : ℕ → Type u
  | 0 => H
  | n+1 => Coordinates K H n × K

instance {K H : Type u} [Field K] [AddCommGroup H] (n : ℕ) :
    AddCommGroup (Coordinates K H n) := by
  induction n with
  | zero => exact ‹AddCommGroup H›
  | succ n ih =>
    change AddCommGroup (Coordinates K H n × K)
    infer_instance

instance {K H : Type u} [Field K] [AddCommGroup H] [Module K H] (n : ℕ) :
    Module K (Coordinates K H n) := by
  induction n with
  | zero => exact ‹Module K H›
  | succ n ih =>
    change Module K (Coordinates K H n × K)
    infer_instance

instance {K H : Type u} [Field K] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] (n : ℕ) : FiniteDimensional K (Coordinates K H n) := by
  induction n with
  | zero => exact ‹FiniteDimensional K H›
  | succ n ih =>
    change FiniteDimensional K (Coordinates K H n × K)
    infer_instance

/-- Construct the unit configuration for every plane dimension `l+4` and
codimension `j+4`. All ranks are obtained by two-grade decompositions. -/
noncomputable def extendedConfiguration (K : Type*) [Field K] [CharZero K] (l : ℕ) :
    (j : ℕ) → Configuration K (Coordinates K (Fin 8 → K) (l+j)) (l+3) (j+4)
  | 0 => common l
  | j+1 => (extendedConfiguration K l j).addComplement
where
  common : (l : ℕ) → Configuration K (Coordinates K (Fin 8 → K) l) (l+3) 4
    | 0 => seedConfiguration K
    | l+1 => (common l).addCommonLine

omit [FiniteDimensional K H] in
/-- In the complement extension of each unit configuration, tilting the
third plane supplies a new kernel vector outside the cone of the extended
planes. This includes the seed with no common factor. -/
theorem Configuration.motion {k c : ℕ} (S : Configuration K H k c) :
    let W := fun i => (S.planes i).map (LinearMap.inl K H K)
    let u := fun i : Fin 3 => if i = 2 then ((0,1) : H × K) else 0
    let y := join (k+1) (0, S.relation 2)
    y ∉ (⨆ i, wedgePiece (W i) (k+1)) ∧
      join (k+1) (y, 0) ∈ ⨆ i, wedgePiece (outside (W i) (u i)) (k+1) :=
  relation_transfer_new_direction S.planes S.relation 2 S.relation_mem S.relation_sum S.relation_outside

/-- The ordinary cone sum enhanced by the transferred motion line. -/
noncomputable def Configuration.enhanced {k c : ℕ} (S : Configuration K H k c) :
    Submodule K (⋀[K]^(k+2) (H × K)) :=
  (⨆ i, wedgePiece ((S.planes i).map (LinearMap.inl K H K)) (k+1)) ⊔
    K ∙ join (k+1) (0, S.relation 2)

theorem Configuration.enhanced_finrank {k c : ℕ} (S : Configuration K H k c) :
    finrank K S.enhanced = 3*(c+1)+1 := by
  let Q := ⨆ i, wedgePiece ((S.planes i).map (LinearMap.inl K H K)) (k+1)
  let y := join (k+1) (0, S.relation 2)
  have hn : y ∉ Q := S.motion.1
  change finrank K ↥(Q ⊔ K ∙ y) = _
  rw [Submodule.finrank_sup_span_singleton hn]
  unfold Q
  rw [finrank_wedgePiece_complement, S.cone, S.radial]
  ring

/-- The split pieces of the three actual tilted tangents. -/
noncomputable def Configuration.tilted {k c : ℕ} (S : Configuration K H k c) :
    Submodule K ((⋀[K]^(k+2) (H × K)) × (⋀[K]^(k+1) (H × K))) :=
  ⨆ i : Fin 3,
    let W := (S.planes i).map (LinearMap.inl K H K)
    let u := if i = 2 then ((0,1) : H × K) else 0
    GraphTransfer.graphSum (wedgePiece W (k+1)) (wedgePiece W k).subtype
      ((wedgeRight (k+1) u).domRestrict (wedgePiece W k))

omit [FiniteDimensional K H] in
/-- The product model recovers the actual tangent sum by the canonical join. -/
theorem Configuration.tilted_map {k c : ℕ} (S : Configuration K H k c) :
    S.tilted.map (join (k+1)) =
      ⨆ i : Fin 3, wedgePiece (outside ((S.planes i).map (LinearMap.inl K H K))
        (if i = 2 then ((0,1) : H × K) else 0)) (k+1) := by
  rw [Configuration.tilted, Submodule.map_iSup]
  exact iSup_congr fun i => (wedgePiece_outside _ _ _).symm

omit [FiniteDimensional K H] in
theorem Configuration.tilted_right {k c : ℕ} (S : Configuration K H k c) :
    PureCone.rightTrace S.tilted =
      ⨆ i, wedgePiece ((S.planes i).map (LinearMap.inl K H K)) k := by
  rw [PureCone.rightTrace, Configuration.tilted, Submodule.map_iSup]
  apply iSup_congr
  intro i
  exact (GraphTransfer.map_snd_graphSum _ _ _).trans (Submodule.range_subtype _)

omit [FiniteDimensional K H] in
/-- The actual trace contains the ordinary cone sum and the transferred line. -/
theorem Configuration.enhanced_le_tilted_trace {k c : ℕ} (S : Configuration K H k c) :
    S.enhanced ≤ PureCone.leftTrace S.tilted := by
  apply sup_le
  · apply iSup_le
    intro i x hx
    apply Submodule.mem_iSup_of_mem i
    exact (GraphTransfer.mem_graphSum_iff _ _ _ _ _).mpr ⟨x,hx,0,by simp,rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hm := S.motion.2
    rw [← S.tilted_map] at hm
    obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp hm
    change (join (k+1) (0, S.relation 2), 0) ∈ S.tilted
    exact join_injective (k+1) he ▸ hz

/-- Adjoining the tilted outside directions produces the exact enhanced trace.
The upper bound is the sum of the dimensions of the three full parent
tangent spaces. The lower bound uses the actual, explicit motion vector. -/
theorem Configuration.tilted_left {k c : ℕ} (S : Configuration K H (k+1) c) :
    PureCone.leftTrace S.tilted = S.enhanced := by
  symm
  apply Submodule.eq_of_le_of_finrank_le S.enhanced_le_tilted_trace
  rw [S.enhanced_finrank]
  have hr : finrank K (PureCone.rightTrace S.tilted) = 3*(k+2)*(c+1)+2 := by
    rw [S.tilted_right]
    exact S.addComplement.tangent
  have hsum : finrank K S.tilted ≤ 3*(1+(k+3)*(c+1)) := by
    let U (i : Fin 3) := outside ((S.planes i).map (LinearMap.inl K H K))
      (if i = 2 then ((0,1) : H × K) else 0)
    have hU (i : Fin 3) : finrank K (U i) = k+3 := by
      unfold U
      rw [finrank_outside, ← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq,
        S.degree]
    have hd : finrank K ((H × K) × K) - (k+3) = c+1 := by
      simp only [Module.finrank_prod, Module.finrank_self, S.ambient]
      omega
    have ht (i : Fin 3) : finrank K (wedgePiece (U i) (k+2)) = 1+(k+3)*(c+1) := by
      rw [finrank_tangent _ (hU i), hd]
    rw [(Submodule.equivMapOfInjective _ (join_injective (k+2)) S.tilted).finrank_eq,
      S.tilted_map]
    change finrank K ↥(⨆ i, wedgePiece (U i) (k+2)) ≤ _
    rw [iSup_fin_three]
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq
      (wedgePiece (U 0) (k+2)) (wedgePiece (U 1) (k+2))
    have h₂ := Submodule.finrank_sup_add_finrank_inf_eq
      (wedgePiece (U 0) (k+2) ⊔ wedgePiece (U 1) (k+2)) (wedgePiece (U 2) (k+2))
    rw [ht, ht] at h₁
    rw [ht] at h₂
    omega
  rw [PureCone.finrank_trace, hr] at hsum
  have hsumEq : 3*(1+(k+3)*(c+1)) = 3*(k+2)*(c+1)+2+(3*(c+1)+1) := by ring
  rw [hsumEq] at hsum
  omega

end

end BDD.GeneralDegree.UnitTransfer
