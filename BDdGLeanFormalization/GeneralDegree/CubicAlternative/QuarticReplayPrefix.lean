module

public import BDdGLeanFormalization.GeneralDegree.FiniteCompletion
public import BDdGLeanFormalization.AmbientExtension
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.CubicSeparated
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative
open UnitTransfer ExteriorOrbit

@[expose] public section

universe u

variable {K H V : Type u} {I : Type*} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

private theorem wedgeRight_mem_quartic {U : Submodule K H} {x : ⋀[K]^3 H}
    (hx : x ∈ powerPiece U 3) (h : H) : wedgeRight 3 h x ∈ wedgePiece U 3 := by
  rw [powerPiece,gradedPart,Submodule.mem_comap] at hx
  change ((wedgeRight 3 h x : ⋀[K]^4 H) : ExteriorAlgebra K H) ∈ supportFiltration U 3 1
  rw [coe_wedgeRight,supportFiltration,ExteriorAlgebra.exteriorPower,pow_one]
  exact Submodule.mul_mem_mul hx ⟨h,rfl⟩

private theorem coe_quartic_ιMulti {r : ℕ} (v : Fin r → H) :
    ((ιMulti K r v : ⋀[K]^r H) : ExteriorAlgebra K H) = ExteriorAlgebra.ιMulti K r v := rfl

private theorem alg_single (v : H) :
    ExteriorAlgebra.ιMulti K 1 (fun _ => v) = ExteriorAlgebra.ι K v := by
  rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one]

private theorem quarticPower_indep [FiniteDimensional K H]
    (hH : 4 ≤ finrank K H) (U : I → Submodule K H)
    (hi : iSupIndep fun i => wedgePiece (U i) 3) :
    iSupIndep fun i => powerPiece (U i) 3 := by
  apply iSupIndep_of_wedge (d := 3) (e := 1) hH hi
  intro i x hx y
  obtain ⟨v,rfl⟩ := (oneEquiv K H).symm.surjective y
  have he : wedge K H 3 1 x ((oneEquiv K H).symm v) = wedgeRight 3 v x := by
    apply Subtype.ext
    simp only [wedge,DirectSum.gMulLHom_apply_apply,SetLike.coe_gMul,
      coe_wedgeRight,oneEquiv_symm_apply,coe_quartic_ιMulti,alg_single]
  rw [he]
  exact wedgeRight_mem_quartic hx v

private noncomputable def quarticCoefficients (U : Submodule K H) :
    (d : ℕ) → Submodule K (⋀[K]^d H)
  | 3 => powerPiece U 3
  | 4 => wedgePiece U 3
  | _ => ⊥

private theorem quartic_wedge_le_ambient [FiniteDimensional K H] [FiniteDimensional K V]
    (U : Submodule K H) :
    wedgePiece (U.map (LinearMap.inl K H V)) 3 ≤ ambientExtension V 4 (quarticCoefficients U) := by
  let F := LinearMap.inl K H V
  let G := LinearMap.inr K H V
  rw [wedgePiece_eq_iSup_wedgeRight ((finBasis K H).prod (finBasis K V))]
  apply iSup_le
  rintro (j|j) y ⟨z,hz,rfl⟩
  · have hz' : z ∈ (powerPiece U 3).map (map 3 F) := by
      rw [powerPiece_map_linear]
      exact hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz'
    rw [Basis.prod_apply]
    change wedgeRight 3 (F (finBasis K H j)) (map 3 F x) ∈ _
    rw [← wedgeRight_natural 3 F x (finBasis K H j)]
    apply Submodule.subset_span
    refine ⟨4,0,rfl,wedgeRight 3 (finBasis K H j) x,wedgeRight_mem_quartic hx _,
      ιMulti K 0 Fin.elim0,?_⟩
    simp only [coe_map,coe_quartic_ιMulti,ExteriorAlgebra.ιMulti_zero_apply,map_one,mul_one]
    rfl
  · have hz' : z ∈ (powerPiece U 3).map (map 3 F) := by
      rw [powerPiece_map_linear]
      exact hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz'
    rw [Basis.prod_apply]
    change wedgeRight 3 (G (finBasis K V j)) (map 3 F x) ∈ _
    apply Submodule.subset_span
    refine ⟨3,1,rfl,x,hx,ιMulti K 1 (fun _ => finBasis K V j),?_⟩
    simp only [coe_wedgeRight,coe_map,coe_quartic_ιMulti,alg_single,
      ExteriorAlgebra.map_apply_ι]
    rfl

/-- Independent ordinary quartic wedge pieces stay independent after adjoining
an arbitrary finite complement and extending their free wedge factor. -/
theorem quartic_wedge_ambient_indep [FiniteDimensional K H] [FiniteDimensional K V]
    (hH : 4 ≤ finrank K H) (U : I → Submodule K H)
    (hi : iSupIndep fun i => wedgePiece (U i) 3) :
    iSupIndep fun i => wedgePiece ((U i).map (LinearMap.inl K H V)) 3 := by
  have hC : ∀ d ≤ 4, iSupIndep (fun i : I => quarticCoefficients (U i) d) := by
    intro d hd
    interval_cases d
    · intro i; exact disjoint_bot_left
    · intro i; exact disjoint_bot_left
    · intro i; exact disjoint_bot_left
    · exact quarticPower_indep hH U hi
    · exact hi
  apply (iSupIndep_ambientExtension (W := V) hC).mono
  intro i
  exact quartic_wedge_le_ambient (U i)


/-- Truncate some of the independent quartic tangents to cone slots
in the same ambient space. The selected subspace still has its full
tangent-plus-cone rank. -/
theorem quartic_tangent_cone_prefix {K H : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {a c : ℕ}
    (T : Fin (a+c) → Submodule K H) (dim : ∀ i, finrank K (T i) = 4)
    (indep : iSupIndep (fun i => wedgePiece (T i) 3)) :
    ∃ (A : Fin a → Submodule K H) (C : Fin c → Submodule K H),
      (∀ i, finrank K (A i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
      finrank K ↥((⨆ i, wedgePiece (A i) 3) ⊔ ⨆ j, wedgePiece (C j) 3) =
        a*(1+4*(finrank K H-4))+c*(finrank K H-3) := by
  let A (i : Fin a) := T (i.castAdd c)
  choose C' hC' using fun j : Fin c => plane_of_dimension (K := K) (H := ↥(T (j.natAdd a))) 3
    (by rw [dim]; decide)
  let C (j : Fin c) := (C' j).map (T (j.natAdd a)).subtype
  have hc (j : Fin c) : finrank K (C j) = 3 :=
    ((Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm).trans (hC' j)
  let W : Fin (a+c) → Submodule K H := Fin.addCases A C
  have le (i : Fin (a+c)) : W i ≤ T i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [W,A]
    · rw [show W (j.natAdd a) = C j from Fin.addCases_right ..]
      exact fun _ hx => (Submodule.mem_map.mp hx).elim fun y hy => hy.2 ▸ y.property
  have hW : iSupIndep (fun i => wedgePiece (W i) 3) := indep.mono (fun i => by
    apply Submodule.comap_mono
    rw [supportFiltration,supportFiltration]
    unfold embeddedPower
    gcongr
    exact le i)
  have tangent (i : Fin a) : finrank K (wedgePiece (A i) 3) = 1+4*(finrank K H-4) :=
    finrank_tangent (A i) (dim _)
  have cone (i : Fin c) : finrank K (wedgePiece (C i) 3) = finrank K H-3 :=
    finrank_cone (C i) (hc i)
  refine ⟨A,C,fun i => dim _,hc,?_⟩
  have split : (⨆ i, wedgePiece (W i) 3) =
      (⨆ i, wedgePiece (A i) 3) ⊔ ⨆ j, wedgePiece (C j) 3 := by
    rw [PureCone.iSup_partition (fun i => wedgePiece (W i) 3)]
    simp only [W,Fin.addCases_left,Fin.addCases_right]
  rw [← split,finrank_iSup_of_indep _ hW,Fin.sum_univ_add]
  have dA (i : Fin a) : finrank K (wedgePiece (W (i.castAdd c)) 3) = 1+4*(finrank K H-4) := by
    rw [show W (i.castAdd c) = A i from Fin.addCases_left ..]
    exact tangent i
  have dC (i : Fin c) : finrank K (wedgePiece (W (i.natAdd a)) 3) = finrank K H-3 := by
    rw [show W (i.natAdd a) = C i from Fin.addCases_right ..]
    exact cone i
  change (∑ i : Fin a, finrank K (wedgePiece (W (i.castAdd c)) 3)) +
    (∑ i : Fin c, finrank K (wedgePiece (W (i.natAdd a)) 3)) = _
  simp only [dA,dC,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

/-- A checked independent order supplies any smaller quartic tangent prefix
in all larger dimensions. The old tangent rank certifies the degree-three
coefficients that appear in the added coordinates. -/
theorem quartic_prefix_of_achieves {K : Type u} [Field K] [Infinite K]
    {height order n count : ℕ} (size : 4+height ≤ n) (counts : count ≤ order)
    (independent : order*tangentSize 4 height ≤ capacity 4 height)
    (achieved : AchievesRoot K ⟨4,height,order⟩) :
    ∃ T : Fin count → Submodule K (Fin n → K), (∀ i, finrank K (T i) = 4) ∧
      iSupIndep (fun i => wedgePiece (T i) 3) := by
  let L := Fin (4+height) → K
  let hd : finrank K L = 4+height := finrank_coord K _
  change min (capacity 4 height) (order*tangentSize 4 height) ≤
    fullGenericRank K 3 (4+height) order at achieved
  rw [min_eq_right independent] at achieved
  obtain ⟨v,hv,rank⟩ := exists_full_maximum_frame (K := K) (p := 3)
    (by omega : 3+1 ≤ 4+height) order
  let U (i : Fin order) : Submodule K L := Submodule.span K (Set.range (v i))
  have ud (i : Fin order) : finrank K (U i) = 4 :=
    (finrank_span_eq_card (hv i)).trans (Fintype.card_fin _)
  have dimension (i : Fin order) : finrank K (wedgePiece (U i) 3) = tangentSize 4 height := by
    rw [finrank_tangent _ (ud i),hd,tangentSize]
    omega
  have indep : iSupIndep (fun i => wedgePiece (U i) 3) := by
    apply indep_of_sum_finrank
    simp only [dimension,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← rank,rank_frameMatrix] at achieved
    exact achieved
  let f : Fin count ↪ Fin order := Fin.castLEEmb counts
  let P (i : Fin count) := U (f i)
  let W := Fin (n-(4+height)) → K
  let F := LinearMap.inl K L W
  let e : (L × W) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_prod,hd,finrank_coord,finrank_coord]; omega)
  let T (i : Fin count) := ((P i).map F).map e.toLinearMap
  have dep := quartic_wedge_ambient_indep (V := W) (U := P) (by omega) (indep.comp f.injective)
  refine ⟨T,fun i => ?_,?_⟩
  · rw [e.finrank_map_eq,← (Submodule.equivMapOfInjective F LinearMap.inl_injective (P i)).finrank_eq]
    exact ud (f i)
  · have moved := LinearMap.iSupIndep_map (extEquiv 4 e).toLinearMap (extEquiv 4 e).injective dep
    have eq (i : Fin count) : ((wedgePiece ((P i).map F) 3).map (extEquiv 4 e).toLinearMap) =
        wedgePiece (T i) 3 := RankCertificate.map_wedgePiece_equiv _ _ _
    rw [← funext eq]
    exact moved

/-- The arithmetic and membership test for the previously proved chunk
variant of quartic dependencies. -/
def quarticChunkCheck (height order n count : ℕ) : Bool :=
  decide (4+height ≤ n ∧ count ≤ order ∧
    order*tangentSize 4 height ≤ replayCapacity 4 height) &&
      finishingKeys.any (fun key => decide (key = ⟨4,height,order⟩))

/-- A predecessor already proved in a finite chunk can be used without
reconstructing its archive route. -/
theorem quartic_prefix_of_finishing_key {K : Type u} [Field K] [CharZero K]
    (h : ExtendedComputeOK) {height order n count : ℕ}
    (member : (⟨4,height,order⟩ : RootKey) ∈ finishingKeys)
    (room : 4+height ≤ n) (count_le : count ≤ order)
    (independent : order*tangentSize 4 height ≤ capacity 4 height) :
    ∃ T : Fin count → Submodule K (Fin n → K), (∀ i, finrank K (T i) = 4) ∧
      iSupIndep (fun i => wedgePiece (T i) 3) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [← finishingChunks_keys K h] at member
  obtain ⟨chunk,_,key⟩ := List.mem_flatMap.mp member
  exact quartic_prefix_of_achieves room count_le independent (chunk.sound _ key)

theorem quartic_prefix_of_checked_chunk {K : Type u} [Field K] [CharZero K]
    (h : ExtendedComputeOK) {height order n count : ℕ}
    (checked : quarticChunkCheck height order n count = true) :
    ∃ T : Fin count → Submodule K (Fin n → K), (∀ i, finrank K (T i) = 4) ∧
      iSupIndep (fun i => wedgePiece (T i) 3) := by
  simp only [quarticChunkCheck,Bool.and_eq_true,decide_eq_true_eq,replayCapacity_eq,List.any_eq_true]
    at checked
  obtain ⟨⟨room,count_le,independent⟩,key,member,rfl⟩ := checked
  exact quartic_prefix_of_finishing_key h member room count_le independent

end
end BDD.GeneralDegree.CubicAlternative
