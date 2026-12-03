module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ReverseEnhancement
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.CubicAlternative

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H]

/-- Wedge a specified quadratic coefficient space with a free ambient
vector and adjoin the specified constant cubic space. -/
noncomputable def supportedCubic (P : Submodule K (⋀[K]^2 H))
    (Q : Submodule K (⋀[K]^3 H)) : Submodule K (⋀[K]^3 H) :=
  (⨆ v : H, P.map (wedgeRight 2 v)) ⊔ Q

/-- Under hyperplane inclusion the free wedge splits into a free vector
in the hyperplane and one copy of the exact quadratic coefficient space. -/
theorem supportedCubic_hyperplane_split (P : Submodule K (⋀[K]^2 H))
    (Q : Submodule K (⋀[K]^3 H)) :
    supportedCubic (P.map (map 2 (LinearMap.inl K H K)))
        (Q.map (map 3 (LinearMap.inl K H K))) =
      ((supportedCubic P Q).prod P).map (join 2) := by
  let f := LinearMap.inl K H K
  let N := supportedCubic (P.map (map 2 f)) (Q.map (map 3 f))
  let T := ((supportedCubic P Q).prod P).map (join 2)
  have gen (x : ⋀[K]^2 H) (v : H) (c : K) :
      wedgeRight 2 (v,c) (map 2 f x) = join 2 (wedgeRight 2 v x,c • x) := by
    apply Subtype.ext
    rw [coe_wedgeRight,coe_join]
    have hv : (v,c) = f v + c • ((0,1) : H × K) := by
      exact Prod.ext (by simp [f]) (by simp [f])
    rw [hv,map_add,map_smul,mul_add,mul_smul_comm]
    simp only [includeAlgebra,coe_map,coe_wedgeRight,map_mul,ExteriorAlgebra.map_apply_ι,
      SetLike.val_smul,map_smul,f]
    rw [smul_mul_assoc]
  have liftQ (x : ⋀[K]^3 H) : map 3 f x = join 2 (x,0) := by
    apply Subtype.ext
    simp [coe_join,includeAlgebra,f]
  change N = T
  apply le_antisymm
  · apply sup_le
    · apply iSup_le
      rintro ⟨v,c⟩ _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [gen]
      exact ⟨_,⟨Submodule.mem_sup_left (Submodule.mem_iSup_of_mem v (Submodule.mem_map_of_mem hx)),
        P.smul_mem c hx⟩,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [liftQ]
      exact ⟨_,⟨Submodule.mem_sup_right hx,P.zero_mem⟩,rfl⟩
  · rintro _ ⟨⟨y,x⟩,hmem,rfl⟩
    obtain ⟨hy,hx⟩ := hmem
    have hl : supportedCubic P Q ≤ N.comap (map 3 f) := by
      apply sup_le
      · apply iSup_le
        rintro v _ ⟨z,hz,rfl⟩
        change map 3 f (wedgeRight 2 v z) ∈ N
        change map (2 + 1) f (wedgeRight 2 v z) ∈ N
        rw [wedgeRight_natural 2 f z v]
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (f v)
          (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hz)))
      · exact fun _ h => Submodule.mem_sup_right (Submodule.mem_map_of_mem h)
    have hzero : join 2 (0,x) ∈ N := by
      have hh := gen x 0 1
      have hw : wedgeRight 2 (0 : H) x = 0 := by
        apply Subtype.ext
        simp
      rw [hw,one_smul] at hh
      rw [← hh]
      exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (0,1)
        (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)))
    have eq : (y,x) = (y,0)+(0,x) := by simp
    rw [eq,map_add,← liftQ]
    exact N.add_mem (hl hy) hzero

/-- A sum of cubic tangent or cone pieces uses the sum of the quadratic
top-wedge coefficient spaces. The cubic summand is free to encode a
local enhancement. -/
theorem supportedCubic_of_wedges [FiniteDimensional K H] {I : Type*} (P : I → Submodule K H)
    (Q : Submodule K (⋀[K]^3 H)) :
    supportedCubic (⨆ i, powerPiece (P i) 2) Q = (⨆ i, wedgePiece (P i) 2) ⊔ Q := by
  let e := finBasis K H
  have one (i : I) : (⨆ v : H, (powerPiece (P i) 2).map (wedgeRight 2 v)) =
      wedgePiece (P i) 2 := by
    apply le_antisymm
    · apply iSup_le
      rintro v _ ⟨x,hx,rfl⟩
      change (x : ExteriorAlgebra K H) ∈ embeddedPower (P i) 2 at hx
      change ((wedgeRight 2 v x : ⋀[K]^3 H) : ExteriorAlgebra K H) ∈ supportFiltration (P i) 2 1
      rw [coe_wedgeRight,supportFiltration,ExteriorAlgebra.exteriorPower,pow_one]
      exact Submodule.mul_mem_mul hx ⟨v,rfl⟩
    · rw [wedgePiece_eq_iSup_wedgeRight e]
      exact iSup_le fun v => le_iSup_of_le (e v) le_rfl
  unfold supportedCubic
  simp only [Submodule.map_iSup]
  rw [iSup_comm]
  simp only [one]

end
end BDD.GeneralDegree.CubicAlternative
