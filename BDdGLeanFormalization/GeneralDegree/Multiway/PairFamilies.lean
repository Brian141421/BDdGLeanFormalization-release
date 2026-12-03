module

public import BDdGLeanFormalization.GeneralDegree.Multiway.CrossPairs
public import BDdGLeanFormalization.GeneralDegree.Multiway.MotionProjection
import Mathlib.Tactic

/-! Transport all pair relation pivots together with the ordered planes. -/

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.Multiway

open UnitTransfer

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

theorem quotient_independent_map {A M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (hf : Function.Injective f)
    (D : Submodule K M) (x : A → M)
    (hli : LinearIndependent K fun a => D.mkQ (x a)) :
    LinearIndependent K fun a => (D.map f).mkQ (f (x a)) := by
  rw [linearIndependent_iff'] at hli ⊢
  intro T b h a ha
  have he : f (∑ t ∈ T, b t • x t) ∈ D.map f := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    simpa only [map_sum,map_smul] using h
  obtain ⟨y,hy,hyx⟩ := Submodule.mem_map.mp he
  have hm : (∑ t ∈ T, b t • x t) ∈ D := hf hyx ▸ hy
  apply hli T b _ a ha
  have hm' : D.mkQ (∑ t ∈ T, b t • x t) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hm
  simpa only [map_sum,map_smul] using hm' 

/-- All pair relations in the ordered family, with independence modulo
the radial span in the same exterior degree. -/
structure PairFamily {s k c : ℕ} (S : RankedTuple K H s k c) where
  i : CrossPair s → Fin s
  j : CrossPair s → Fin s
  distinct : ∀ a, i a ≠ j a
  vector : CrossPair s → ⋀[K]^(k+1) H
  left_mem : ∀ a, vector a ∈ wedgePiece (S.planes (i a)) k
  right_mem : ∀ a, vector a ∈ wedgePiece (S.planes (j a)) k
  independent : LinearIndependent K
    (fun a => (⨆ r, powerPiece (S.planes r) (k+1)).mkQ (vector a))

namespace PairFamily

variable [FiniteDimensional K H] [FiniteDimensional K V]

noncomputable def forward {s : ℕ} (hs : 1 ≤ s) : PairFamily (forwardTuple K hs) := by
  classical
  choose i j hij hi hj using crossVector_incidence K (s := s)
  exact ⟨i,j,hij,crossVector K,hi,hj,crossVector_independent_mod_radial K s⟩

variable {s k c : ℕ} {S : RankedTuple K H s k c}

noncomputable def map (P : PairFamily S) (e : H ≃ₗ[K] V) : PairFamily (S.map e) := by
  let f := extEquiv (k+1) e
  have hT (i : Fin s) : (wedgePiece (S.planes i) k).map f.toLinearMap =
      wedgePiece ((S.map e).planes i) k := RankCertificate.map_wedgePiece_equiv e _ _
  have hD : (⨆ i, powerPiece (S.planes i) (k+1)).map f.toLinearMap =
      ⨆ i, powerPiece ((S.map e).planes i) (k+1) := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => ExteriorSquare.powerPiece_map_linear e.toLinearMap _ _
  refine ⟨P.i,P.j,P.distinct,fun a => f (P.vector a),fun a => ?_,fun a => ?_,?_⟩
  · rw [← hT]; exact Submodule.mem_map_of_mem (P.left_mem a)
  · rw [← hT]; exact Submodule.mem_map_of_mem (P.right_mem a)
  · rw [← hD]
    exact quotient_independent_map _ f.injective _ _ P.independent

noncomputable def dual {c : ℕ} {S : RankedTuple K H s k (c+1)}
    (P : PairFamily S) : PairFamily S.dual := by
  let D := complementDuality
    (LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self]))
    S.ambient.symm
  have hT (i : Fin s) : (wedgePiece (S.planes i) k).map D.toLinearMap =
      wedgePiece (S.dual.planes i) c := map_tangent_complementDuality _ _ _ (S.plane_dim i)
  have hD : (⨆ i, powerPiece (S.planes i) (k+1)).map D.toLinearMap =
      ⨆ i, powerPiece (S.dual.planes i) (c+1) := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => map_radial_complementDuality _ _ _ (S.plane_dim i)
  refine ⟨P.i,P.j,P.distinct,fun a => D (P.vector a),fun a => ?_,fun a => ?_,?_⟩
  · rw [← hT]; exact Submodule.mem_map_of_mem (P.left_mem a)
  · rw [← hT]; exact Submodule.mem_map_of_mem (P.right_mem a)
  · rw [← hD]
    exact quotient_independent_map _ D.injective _ _ P.independent

def castCodimension {c₁ c₂ : ℕ} (h : c₁ = c₂)
    {S : RankedTuple K H s k c₁} (P : PairFamily S) : PairFamily (h ▸ S) := by
  cases h
  exact P

noncomputable def reverse {s : ℕ} (hs : 2 ≤ s) : PairFamily (reverseTuple K hs) := by
  have he : s*2-2 = (s*2-3)+1 := by omega
  exact ((castCodimension he (forward (K := K) (by omega : 1 ≤ s))).dual).map
    (dualCoordinates K s)

set_option maxHeartbeats 1500000 in
noncomputable def addCommon (P : PairFamily S) : PairFamily S.addCommon := by
  let f : (⋀[K]^(k+1) H) →ₗ[K] ⋀[K]^(k+2) (H×K) :=
    (join (k+1)).comp (LinearMap.inr K _ _)
  have hT (r : Fin s) : wedgePiece (S.addCommon.planes r) (k+1) =
      ((wedgePiece (S.planes r) (k+1)).prod (wedgePiece (S.planes r) k)).map (join (k+1)) :=
    ordinary_outside_template k (S.planes r)
  have hD : (⨆ i, powerPiece (S.planes i) (k+1)).map f =
      ⨆ i, powerPiece (S.addCommon.planes i) (k+2) := by
    change _ = ⨆ i, powerPiece (outside (S.planes i) 0) (k+2)
    rw [radial_common_line (k+1) S.planes (fun r => (S.plane_dim r).le)]
    dsimp only [f]
    rw [Submodule.map_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Submodule.zero_mem _,hy⟩
    · rintro ⟨hl,hr⟩
      have hl' : x.1 = 0 := by simpa using hl
      exact ⟨x.2,hr,Prod.ext hl'.symm rfl⟩
  refine ⟨P.i,P.j,P.distinct,fun a => f (P.vector a),fun a => ?_,fun a => ?_,?_⟩
  · rw [hT]
    exact Submodule.mem_map_of_mem ⟨Submodule.zero_mem _,P.left_mem a⟩
  · rw [hT]
    exact Submodule.mem_map_of_mem ⟨Submodule.zero_mem _,P.right_mem a⟩
  · rw [← hD]
    exact quotient_independent_map f ((join_injective (K := K) (H := H) (k+1)).comp
      (LinearMap.inr_injective (R := K) (M := ⋀[K]^(k+2) H) (M₂ := ⋀[K]^(k+1) H))) _ _ P.independent

noncomputable def common (P : PairFamily S) :
    (a : ℕ) → PairFamily (S.common a)
  | 0 => P
  | a+1 => (common P a).addCommon

end PairFamily

end
end BDD.GeneralDegree.Multiway
