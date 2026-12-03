module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Complement
import Mathlib.Tactic

/-! Exact left traces for actual forward and reverse multiway motions. -/

open Module exteriorPower exteriorPower.Hyperplane Function Set

namespace BDD.GeneralDegree.Multiway
open UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  {s k c : ℕ} {S : RankedTuple K H s k c} (P : PairFamily S) {n : ℕ}
  (v : Fin s → Fin n → K)

namespace PairFamily

/-- The actual transferred vectors, using the same motions in the tilt. -/
noncomputable def transfer (a : CrossPair s) :
    ⋀[K]^(k+2) (H × (Fin n → K)) :=
  let x := exteriorPower.map (k+1) (LinearMap.inl K H _) (P.vector a)
  wedgeRight (k+1) (0,v (P.i a)) x - wedgeRight (k+1) (0,v (P.j a)) x

noncomputable def enhancement : Submodule K (⋀[K]^(k+2) (H × (Fin n → K))) :=
  (⨆ r, wedgePiece ((S.withComplement n).planes r) (k+1)) ⊔
    Submodule.span K (range (P.transfer v))

set_option maxHeartbeats 1200000 in
/-- The transfer family is independent modulo the cone sum. Each pair can
be detected using a different complementary coordinate. -/
theorem transfer_independent (hv : Injective v) :
    LinearIndependent K (fun a => (⨆ r, wedgePiece ((S.withComplement n).planes r) (k+1)).mkQ
      (P.transfer v a)) := by
  have hC : (⨆ r, wedgePiece ((S.withComplement n).planes r) (k+1)) =
      ⨆ r, wedgePiece ((S.planes r).map (LinearMap.inl K H (Fin n → K))) (k+1) :=
    iSup_congr fun r => congrArg (fun W => wedgePiece W (k+1)) (S.withComplement_planes n r)
  rw [hC]
  refine transfer_independent_mod_cones (k+1) S.planes v P.i P.j P.vector P.independent ?_
  intro a
  have hn := hv.ne (P.distinct a)
  have hex : ∃ d, v (P.i a) d ≠ v (P.j a) d := by
    by_contra h
    push Not at h
    exact hn (funext h)
  obtain ⟨d,hd⟩ := hex
  exact ⟨LinearMap.proj d,hd⟩

private theorem transfer_disjoint (hv : Injective v) :
    Disjoint (⨆ r, wedgePiece ((S.withComplement n).planes r) (k+1))
      (Submodule.span K (range (P.transfer v))) := by
  classical
  let C := ⨆ r, wedgePiece ((S.withComplement n).planes r) (k+1)
  have hi := Fintype.linearIndependent_iff.mp (P.transfer_independent v hv)
  rw [Submodule.disjoint_def]
  intro z hz hspan
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan
  obtain ⟨b,rfl⟩ := hspan
  have hz' : C.mkQ (∑ a, b a • P.transfer v a) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hz
  have hb := hi b (by simpa only [map_sum,map_smul] using hz')
  simp [hb]

/-- Exact enhancement, proved in the same tilted family as the right
tangent trace. This theorem uses the actual independently detected pairs. -/
theorem leftTrace_eq_enhancement (hv : Injective v) :
    PureCone.leftTrace ((S.withComplement n).tilted (fun i => (0,v i))) =
      P.enhancement v := by
  let M := exteriorPower.map (k+1) (LinearMap.inl K H (Fin n → K))
  have hm (i : Fin s) (x : ⋀[K]^(k+1) H) (hx : x ∈ wedgePiece (S.planes i) k) :
      M x ∈ wedgePiece ((S.withComplement n).planes i) k := by
    rw [RankedTuple.withComplement_planes]
    exact wedgePiece_map_le _ _ _ (Submodule.mem_map_of_mem hx)
  exact (S.withComplement n).tilted_exact_of_disjoint _ P.i P.j
    (fun a => M (P.vector a)) (fun a => hm _ _ (P.left_mem a))
    (fun a => hm _ _ (P.right_mem a)) (card_crossPair s)
    ((P.transfer_independent v hv).of_comp) (P.transfer_disjoint v hv)

/-- The exact rank of the enhancement for a family of distinct motions. -/
theorem enhancement_rank (hv : Injective v) :
    finrank K (P.enhancement v) = s*(c+n)+loss s := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (⨆ r, wedgePiece ((S.withComplement n).planes r) (k+1))
    (Submodule.span K (range (P.transfer v)))
  rw [(P.transfer_disjoint v hv).eq_bot,finrank_bot,add_zero,
    (S.withComplement n).cone,finrank_span_eq_card (P.transfer_independent v hv).of_comp,
    card_crossPair s] at h
  exact h


include P in
/-- An actual simultaneous tilted family attains the sum of the parent
tangent dimensions. -/
theorem tilted_rank (hv : Injective v) :
    finrank K ((S.withComplement n).tilted (fun i => (0,v i))) =
      s*((k+2)*(c+n)+1) := by
  rw [PureCone.finrank_trace,P.leftTrace_eq_enhancement v hv,P.enhancement_rank v hv,
    RankedTuple.tilted_right,add_assoc,add_comm (loss s),(S.withComplement n).tangent]
  ring

end PairFamily

/-- Forward directions are distinct coordinate vectors. -/
def forwardDirections (h : s ≤ n) (i : Fin s) : Fin n → K :=
  Pi.single (Fin.castLE h i) (1 : K)

theorem forwardDirections_injective (h : s ≤ n) :
    Injective (forwardDirections (K := K) h) := by
  intro i j he
  by_contra hn
  have hn' : Fin.castLE h j ≠ Fin.castLE h i := fun e => hn ((Fin.castLE_injective h e).symm)
  have hcoord := congrFun he (Fin.castLE h i)
  simp [forwardDirections, hn'.symm] at hcoord

/-- Reverse directions use the same coordinate, with distinct scalars. -/
def reverseDirections (h : 0 < n) (i : Fin s) : Fin n → K :=
  Pi.single ⟨0,h⟩ (i.val : K)

theorem reverseDirections_injective [CharZero K] (h : 0 < n) :
    Injective (reverseDirections (K := K) (s := s) h) := by
  intro i j he
  apply Fin.ext
  apply Nat.cast_injective (R := K)
  simpa [reverseDirections] using congrFun he (⟨0,h⟩ : Fin n)

end
end BDD.GeneralDegree.Multiway
