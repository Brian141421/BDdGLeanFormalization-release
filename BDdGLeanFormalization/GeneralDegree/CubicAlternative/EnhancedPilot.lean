module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FrozenPilot
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.EnhancedStability
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedRight
public import BDdGLeanFormalization.GeneralDegree.Multiway.SplitModels
public import BDdGLeanFormalization.GeneralDegree.Multiway.Templates
import Mathlib.Tactic

open exteriorPower Module ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer FixedRectangular SmallBlocks

@[expose] public section

/-- Freeze the entire forward enhanced group on its first three axes per
pair, and add all requested ordinary cofactors in the stable quotient. -/
theorem forward_enhanced_frozen_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s m a c b R : ℕ} (hs : 1 ≤ s) (hm : 4 ≤ m)
    (hd : 10 ≤ 3*s+m)
    (hbase : (a+s+c)*(3*(3*s+m)-8) ≤ (3*s+m).choose 3)
    (hR : R = s*(s*2-2+(s+m))+loss s+ordinaryCubicNominal (3*s+m) a c 0)
    (hcut : R+(b-1)*4+3*(3*(3*s+m)-8) < (3*s+m).choose 3) :
    CubicMixedRank ((PairFamily.forward (K := K) hs).enhancement
      (forwardDirections (show s ≤ s+m by omega))) a c b (R+4*b) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let V := (Ax s → K) × (Fin (s+m) → K)
  let B := (Ax s → K) × (Fin s → K)
  let H := Fin m → K
  let e := motionSupportEquiv K (Ax s → K) s m
  let Q₀ : Submodule K (⋀[K]^3 V) := (PairFamily.forward (K := K) hs).enhancement
    (forwardDirections (show s ≤ s+m by omega))
  let Q : Submodule K (⋀[K]^3 (B × H)) := Q₀.map (exteriorPower.map 3 e.toLinearMap)
  have hV : finrank K V = 3*s+m := by
    simp [V,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Ax]
    omega
  have hB : finrank K (B × H) = 3*s+m := by
    rw [← e.finrank_eq,hV]
  let d : (Fin (3*s+m) → K) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by simp [hV])
  have hp := (ordinary_cubic_prefix_of_computations (K := K) hc
    (n := 3*s+m) (a := a+s) (c := c) (b := 0) hd hbase (Or.inl rfl)).map_equiv d
  rw [Submodule.map_bot,← hV] at hp
  have h₀ := cubic_prefix_replacing_proxy (a := a) (c := c) (s := s)
    (by omega) (by omega) Q₀ hp
    (forward_enhanced_in_proxy_tangents hs (by omega) (LinearEquiv.refl K V))
  have hQ₀ : finrank K Q₀ = s*(s*2-2+(s+m))+loss s :=
    (PairFamily.forward (K := K) hs).enhancement_rank _
      (forwardDirections_injective (show s ≤ s+m by omega))
  rw [hQ₀,hV,← hR] at h₀
  have hQ : finrank K Q = s*(s*2-2+(s+m))+loss s :=
    ((extEquiv 3 e).finrank_map_eq Q₀).trans hQ₀
  have ht : Q ≠ ⊤ := by
    intro he
    rw [he,finrank_top,exteriorPower.finrank_eq,hB] at hQ
    omega
  have h := cubic_fixed_background_extension Q (forward_enhancement_stable hs)
    ht (by omega) (by simpa [H] using hm) (h₀.map_equiv e) (b := b)
    (Or.inr (by rw [hB]; exact Nat.mul_comm 3 _ ▸ hcut))
  have hout := h.map_equiv e.symm
  have heq : Q.map (exteriorPower.map 3 e.symm.toLinearMap) = Q₀ :=
    (Submodule.map_symm_eq_iff (extEquiv 3 e)).mpr rfl
  rwa [heq] at hout

/-- The original enhanced radial group persists throughout the frozen
cofactor extension of plan 8368. -/
theorem plan8368 {K : Type*} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK) :
    CubicMixedRank ((PairFamily.forward (K := K) (s := 22) (by decide)).enhancement
      (forwardDirections (n := 344) (by decide))) 5910 1049 602140 9654850 := by
  exact forward_enhanced_frozen_of_computations hc (a := 5910) (c := 1049) (b := 602140)
    (R := 7246290) (s := 22) (m := 322) (by decide) (by decide) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (by decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- The degree-four enhanced split of the Gr(4,390) left path admits
the full frozen cubic rank on the right of its actual local product. -/
theorem plan8368_split_model {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    ∃ M : SplitModel K ((Ax 22 → K) × (Fin 344 → K)) (Coord K 389) (Coord K 388)
        (correlatedTemplateAt K 4 385 .enhanced false (.multi 22)) ⊥ 9416 false,
      M.left = ⊥ ∧ CubicMixedRank M.right 5910 1049 602140 9654850 := by
  let P := PairFamily.forward (K := K) (s := 22) (by decide)
  let v : Fin 22 → Fin 344 → K := forwardDirections (by decide)
  let M := P.enhancedSplit (W := Coord K 388) 0 385 (by decide) v
    (forwardDirections_injective (by decide))
  have hP : P.enhancedTemplate (q := 4) (h := 385) (by decide) (by decide) v =
      correlatedTemplateAt K 4 385 .enhanced false (.multi 22) := by
    simp only [correlatedTemplateAt, Bool.false_eq_true, ite_false, forwardTemplateAt,
      dite_eq_left (show 3 ≤ 22 by decide), dite_eq_left (show 3 ≤ 4 by decide),
      dite_eq_left (show 22 ≤ 385+1-(22*2-2) by decide)]
    rfl
  have hr := plan8368 (K := K) hc
  exact ⟨⟨M.left,M.right,hP ▸ M.parentOrbit,M.right_dim,M.childOrbit⟩,rfl,hr⟩

end
end BDD.GeneralDegree.CubicAlternative
