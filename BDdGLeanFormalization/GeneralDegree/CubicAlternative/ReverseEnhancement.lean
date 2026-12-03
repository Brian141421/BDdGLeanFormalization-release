module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Proxy
public import BDdGLeanFormalization.GeneralDegree.Multiway.NormalForms
import Mathlib.Tactic

/-! Reverse cubic enhancement by containment and the exact tilted rank. -/

open Module exteriorPower exteriorPower.Hyperplane Set

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup V] [Module K V]

theorem wedgeRight_natural (k : ℕ) (f : H →ₗ[K] V) (x : ⋀[K]^k H) (v : H) :
    exteriorPower.map (k+1) f (wedgeRight k v x) =
      wedgeRight k (f v) (exteriorPower.map k f x) := by
  apply Subtype.ext
  simp only [coe_map,coe_wedgeRight,map_mul,ExteriorAlgebra.map_apply_ι]

def splitTwo : (H × (Fin 2 → K)) ≃ₗ[K] ((H × K) × K) :=
  ((LinearEquiv.refl K H).prodCongr (LinearEquiv.finTwoArrow K K)).trans
    (LinearEquiv.prodAssoc K H K K).symm

theorem splitTwo_inl :
    (splitTwo (K := K) (H := H)).toLinearMap.comp (LinearMap.inl K H (Fin 2 → K)) =
      (LinearMap.inl K (H×K) K).comp (LinearMap.inl K H K) := by
  apply LinearMap.ext
  intro x
  rfl

theorem splitTwo_reverseDirections {s : ℕ} (i : Fin s) :
    splitTwo (K := K) (H := H) ((0,reverseDirections (K := K) (n := 2) (by decide) i)) =
      ((0,(i.val : K)),0) := by
  change ((0, reverseDirections (n := 2) (by decide) i 0),
    reverseDirections (n := 2) (by decide) i 1) = _
  simp [reverseDirections]

variable [FiniteDimensional K H]

namespace Reverse
variable {s k c : ℕ} {S : RankedTuple K H s k c} (P : PairFamily S)

noncomputable def reverseRadials : Submodule K (⋀[K]^(k+1) (H×K)) :=
  ⨆ i, powerPiece (S.addComplement.planes i) (k+1)

noncomputable def firstBlock : Submodule K (⋀[K]^(k+2) ((H×K)×K)) :=
  ((⊤ : Submodule K (⋀[K]^(k+2) (H×K))).prod (reverseRadials (S := S))).map (join (k+1))

/-- All transfers are supported on the first block, while ordinary cones
have exactly their old radial contributions in the last coordinate. -/
theorem enhancement_le_firstBlock :
    (P.enhancement (reverseDirections (n := 2) (by decide))).map
      (exteriorPower.map (k+2) (splitTwo (K := K) (H := H)).toLinearMap) ≤ firstBlock (S := S) := by
  unfold PairFamily.enhancement
  rw [Submodule.map_sup]
  apply sup_le
  · rw [Submodule.map_iSup]
    apply iSup_le
    intro i
    let e := splitTwo (K := K) (H := H)
    change ((wedgePiece ((S.withComplement 2).planes i) (k+1)).map
      (exteriorPower.map (k+2) e.toLinearMap)) ≤ _
    rw [RankCertificate.map_wedgePiece_equiv e ((S.withComplement 2).planes i) (k+1)]
    have hplane : ((S.withComplement 2).planes i).map e.toLinearMap =
        (S.addComplement.planes i).map (LinearMap.inl K (H×K) K) := by
      rw [RankedTuple.withComplement_planes,← Submodule.map_comp,
        show e.toLinearMap.comp (LinearMap.inl K H (Fin 2 → K)) = _ from splitTwo_inl,
        Submodule.map_comp]
      rfl
    rw [hplane]
    rw [ordinary_inside_template]
    apply Submodule.map_mono
    exact Submodule.prod_mono le_top (le_iSup (fun j => powerPiece (S.addComplement.planes j) (k+1)) i)
  · rw [Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    let f := (splitTwo (K := K) (H := H)).toLinearMap
    have hterm (i : Fin s) : exteriorPower.map (k+2) f
          (wedgeRight (k+1) (0,reverseDirections (n := 2) (by decide) i)
            (exteriorPower.map (k+1) (LinearMap.inl K H _) (P.vector a))) ∈
          firstBlock (S := S) := by
      let g := LinearMap.inl K (H×K) K
      let x := exteriorPower.map (k+1) (LinearMap.inl K H K) (P.vector a)
      have hx : exteriorPower.map (k+1) f
            (exteriorPower.map (k+1) (LinearMap.inl K H (Fin 2 → K)) (P.vector a)) =
          exteriorPower.map (k+1) g x := by
        change ((exteriorPower.map (k+1) f).comp
            (exteriorPower.map (k+1) (LinearMap.inl K H (Fin 2 → K)))) (P.vector a) =
          ((exteriorPower.map (k+1) g).comp
            (exteriorPower.map (k+1) (LinearMap.inl K H K))) (P.vector a)
        rw [← exteriorPower.map_comp,← exteriorPower.map_comp,
          show f.comp (LinearMap.inl K H (Fin 2 → K)) = g.comp (LinearMap.inl K H K) from splitTwo_inl]
      have hy : f (0,reverseDirections _ i) = g (0,(i.val : K)) :=
        splitTwo_reverseDirections i
      rw [wedgeRight_natural,hx,hy,← wedgeRight_natural]
      let w := wedgeRight (k+1) (0,(i.val : K)) x
      have hj : exteriorPower.map (k+2) (LinearMap.inl K (H×K) K) w =
          join (k+1) (w,0) := by
        apply Subtype.ext
        simp [coe_map,coe_join,includeAlgebra]
      rw [hj]
      exact Submodule.mem_map_of_mem ⟨Submodule.mem_top,Submodule.zero_mem _⟩
    rw [PairFamily.transfer,map_sub]
    exact Submodule.sub_mem _ (hterm (P.i a)) (hterm (P.j a))

theorem firstBlock_rank :
    finrank K (firstBlock (S := S)) = (k+1+c+1).choose (k+2)+s := by
  rw [firstBlock,← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
    PureCone.finrank_trace,PureCone.leftTrace,PureCone.rightTrace,
    Submodule.prod_comap_inl,Submodule.prod_map_snd,finrank_top,
    exteriorPower.finrank_eq,Module.finrank_prod,Module.finrank_self,S.ambient,
    reverseRadials,S.addComplement.radial]

/-- The characteristic-zero reverse enhancement is the full first block
plus exactly the radial contribution in the last coordinate. -/
theorem reverse_firstBlock [CharZero K] (hs : 2 ≤ s) :
    ((PairFamily.reverse (K := K) hs).enhancement (reverseDirections (n := 2) (by decide))).map
      (exteriorPower.map (s*2-3+2) (splitTwo (K := K) (H := Ax s → K)).toLinearMap) =
      firstBlock (S := reverseTuple K hs) := by
  let T := reverseTuple K hs
  let P := PairFamily.reverse (K := K) hs
  let e := splitTwo (K := K) (H := Ax s → K)
  let v := reverseDirections (K := K) (s := s) (n := 2) (by decide)
  change ((P.enhancement v).map (extEquiv (s*2-3+2) e).toLinearMap) = firstBlock (S := T)
  apply Submodule.eq_of_le_of_finrank_le (enhancement_le_firstBlock P)
  change finrank K (firstBlock (S := T)) ≤
    finrank K ((P.enhancement v).map (extEquiv (s*2-3+2) e).toLinearMap)
  rw [(extEquiv (s*2-3+2) e).finrank_map_eq,
    P.enhancement_rank v (reverseDirections_injective (by decide)),firstBlock_rank]
  have h₁ : s*2-3+1+2+1 = s*2+1 := by omega
  have h₂ : s*2-3+2 = s*2+1-2 := by omega
  rw [h₁,h₂,Nat.choose_symm (by omega : 2 ≤ s*2+1)]
  rw [Nat.choose_two_right]
  have he : (s*2+1)*(s*2) = ((s*2+1)*s)*2 := by ring
  rw [show s*2+1-1=s*2 by omega, he, Nat.mul_div_cancel _ (by decide)]
  unfold loss
  have hh : 2*s*(s-1)+2*s = 2*s*s := by
    rw [← Nat.mul_succ,show (s-1).succ=s by omega]
  have hmul : (s*2+1)*s = 2*s*s+s := by ring
  rw [hmul]
  omega


/-- Separate the full cube in the hyperplane from the original cone sum.
The latter supplies precisely the radial components in the last direction. -/
theorem firstBlock_eq_powers_cones :
    firstBlock (S := S) =
      powerPiece (LinearMap.inl K (H×K) K).range (k+2) ⊔
        ⨆ i, wedgePiece ((S.addComplement.planes i).map (LinearMap.inl K (H×K) K)) (k+1) := by
  let f := LinearMap.inl K (H×K) K
  let g := join (K := K) (H := H×K) (k+1)
  let L := LinearMap.inl K (⋀[K]^(k+2) (H×K)) (⋀[K]^(k+1) (H×K))
  let R := LinearMap.inr K (⋀[K]^(k+2) (H×K)) (⋀[K]^(k+1) (H×K))
  have he : g.comp L = exteriorPower.map (k+2) f := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp [g,L,f,coe_join,coe_map,includeAlgebra]
  have hp : powerPiece f.range (k+2) =
      ((⊤ : Submodule K (⋀[K]^(k+2) (H×K))).map L).map g := by
    rw [ThreePlane.powerPiece_range,← Submodule.map_comp,he,Submodule.map_top]
  have hw : (⨆ i, wedgePiece ((S.addComplement.planes i).map f) (k+1)) =
      ((⨆ i, wedgePiece (S.addComplement.planes i) (k+1)).prod (reverseRadials (S := S))).map g := by
    simp_rw [f,ordinary_inside_template,← Submodule.map_iSup,iSup_prod_eq]
    rfl
  change firstBlock (S := S) =
    powerPiece f.range (k+2) ⊔ ⨆ i, wedgePiece ((S.addComplement.planes i).map f) (k+1)
  rw [hp,hw,firstBlock,LinearMap.prod_eq_sup_map,LinearMap.prod_eq_sup_map,Submodule.map_sup,
    Submodule.map_sup]

  have hle : ((⨆ i, wedgePiece (S.addComplement.planes i) (k+1)).map L).map g ≤
      ((⊤ : Submodule K (⋀[K]^(k+2) (H×K))).map L).map g :=
    Submodule.map_mono (Submodule.map_mono le_top)
  rw [← sup_assoc,sup_eq_left.mpr hle]

/-- Exact cubic form in the dual. The common term consists of the cubic
forms with the last dual coordinate. Each additional cube is the
annihilator of one ordered reverse plane. -/
theorem reverse_cubic_dual [CharZero K] (hs : 2 ≤ s)
    (vol : (⋀[K]^(finrank K (((Ax s → K)×K)×K)) (((Ax s → K)×K)×K)) ≃ₗ[K] K)
    (hd : (s*2-3+2)+3 = finrank K (((Ax s → K)×K)×K)) :
    let E := ((PairFamily.reverse (K := K) hs).enhancement
      (reverseDirections (n := 2) (by decide))).map
        (exteriorPower.map (s*2-3+2) (splitTwo (K := K) (H := Ax s → K)).toLinearMap)
    let Z := LinearMap.inl K ((Ax s → K)×K) K
    E.map (complementDuality vol hd).toLinearMap =
      degreeFiltration Z.range.dualAnnihilator 3 1 ⊔
        ⨆ i, powerPiece (((reverseTuple K hs).addComplement.planes i).map Z).dualAnnihilator 3 := by
  dsimp only
  rw [reverse_firstBlock hs,firstBlock_eq_powers_cones,Submodule.map_sup,Submodule.map_iSup]
  congr 1
  · rw [← degreeFiltration_self, map_degreeFiltration_complementDuality]
    congr 1
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective,Module.finrank_prod,
      Module.finrank_pi,Fintype.card_fin,Module.finrank_self]
    omega
  · apply iSup_congr
    intro i
    apply map_cone_complementDuality vol hd
    rw [← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq,
      RankedTuple.plane_dim]

end Reverse
end
end BDD.GeneralDegree.CubicAlternative
