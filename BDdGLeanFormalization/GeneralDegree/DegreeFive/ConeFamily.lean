module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.LimitSeed
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Enhanced
import Mathlib.Tactic

/-! # Degree-five cone frames with a canonical nonzero orbit and common-line limit -/

open Module exteriorPower exteriorPower.Hyperplane Set

namespace BDD.GeneralDegree.DegreeFive
open UnitTransfer
@[expose] public section

universe u
variable (K : Type u) [Field K]

abbrev ConeHyperplane (j : ℕ) := Coordinates K (Six K × K) j

/-- The first scalar component is the distinguished complement; the last is the split line. -/
def baseConeMap (t : K) : (Fin 8 → K) →ₗ[K] ((Six K × K) × K) where
  toFun w := ((![w 1,w 2,w 3,w 5,w 6,w 7],2*t*w 4),-w 0+2*w 4)
  map_add' a b := by ext i <;> first | (fin_cases i <;> simp) | (simp; ring)
  map_smul' c a := by ext i <;> first | (fin_cases i <;> simp) | (simp [smul_eq_mul]; ring)

theorem baseConeMap_apply (t : K) (w : Fin 8 → K) :
    baseConeMap K t w = ((![w 1,w 2,w 3,w 5,w 6,w 7],2*t*w 4),-w 0+2*w 4) := rfl

noncomputable def baseConeEquiv (t : K) (ht : t ≠ 0) [CharZero K] :
    (Fin 8 → K) ≃ₗ[K] ((Six K × K) × K) :=
  { baseConeMap K t with
    invFun := fun w => ![-w.2+w.1.2/t,w.1.1 0,w.1.1 1,w.1.1 2,
      w.1.2/(2*t),w.1.1 3,w.1.1 4,w.1.1 5]
    left_inv := by
      intro w
      funext i
      fin_cases i <;> simp [baseConeMap] <;> field_simp; ring
    right_inv := by
      rintro ⟨⟨x,g⟩,f⟩
      ext i
      · fin_cases i <;> rfl
      · change 2*t*(g/(2*t)) = g
        field_simp
      · change -(-f+g/t)+2*(g/(2*t)) = f
        field_simp
        ring }

def swapLast (H : Type u) [AddCommGroup H] [Module K H] :
    ((H × K) × K) ≃ₗ[K] ((H × K) × K) :=
  { toFun := fun w => ((w.1.1,w.2),w.1.2)
    invFun := fun w => ((w.1.1,w.2),w.1.2)
    left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
    right_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def extendConeMap (t : K) : (j : ℕ) →
    Coordinates K (Fin 8 → K) (0+j) →ₗ[K] (ConeHyperplane K j × K)
  | 0 => baseConeMap K t
  | j+1 => (swapLast K (ConeHyperplane K j)).toLinearMap.comp
    ((extendConeMap t j).prodMap (LinearMap.id : K →ₗ[K] K))

noncomputable def extendConeEquiv (t : K) (ht : t ≠ 0) [CharZero K] : (j : ℕ) →
    Coordinates K (Fin 8 → K) (0+j) ≃ₗ[K] (ConeHyperplane K j × K)
  | 0 => baseConeEquiv K t ht
  | j+1 => ((extendConeEquiv t ht j).prodCongr (LinearEquiv.refl K K)).trans
    (swapLast K (ConeHyperplane K j))

theorem extendConeEquiv_map (t : K) (ht : t ≠ 0) [CharZero K] (j : ℕ) :
    (extendConeEquiv K t ht j).toLinearMap = extendConeMap K t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext v : 1
    change ((swapLast K (ConeHyperplane K j)) (((extendConeEquiv K t ht j).toLinearMap v.1),v.2)) =
      ((swapLast K (ConeHyperplane K j)) ((extendConeMap K t j v.1),v.2))
    rw [ih]

def canonicalConeFrame : (j : ℕ) → Fin 3 → Fin 4 → Coordinates K (Fin 8 → K) (0+j)
  | 0 => seedFrame K
  | j+1 => fun i r => (canonicalConeFrame j i r,0)

theorem canonicalConeFrame_span [CharZero K] (j : ℕ) (i : Fin 3) :
    Submodule.span K (range (canonicalConeFrame K j i)) = (extendedConfiguration K 0 j).planes i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change _ = ((extendedConfiguration K 0 j).planes i).map (LinearMap.inl K _ K)
    rw [← ih,Submodule.map_span,← range_comp]
    rfl

def coneFrameAt (j : ℕ) (t : K) (i : Fin 3) (r : Fin 4) : ConeHyperplane K j × K :=
  extendConeMap K t j (canonicalConeFrame K j i r)

theorem extendConeMap_affine (j : ℕ) (t : K) (v : Coordinates K (Fin 8 → K) (0+j)) :
    extendConeMap K t j v = extendConeMap K 0 j v +
      t • (extendConeMap K 1 j v-extendConeMap K 0 j v) := by
  induction j with
  | zero =>
    change (Fin 8 → K) at v
    change baseConeMap K t v = baseConeMap K 0 v+t • (baseConeMap K 1 v-baseConeMap K 0 v)
    rw [baseConeMap_apply K t v,baseConeMap_apply K (0:K) v,baseConeMap_apply K (1:K) v]
    apply Prod.ext
    · apply Prod.ext
      · change _ = _ + t • (_ - _)
        simp
      · change 2*t*v 4 = 2*0*v 4+t*(2*1*v 4-2*0*v 4)
        ring
    · change -v 0+2*v 4 = (-v 0+2*v 4)+t*((-v 0+2*v 4)-(-v 0+2*v 4))
      ring
  | succ j ih =>
    let f (a : K) := extendConeMap K a j v.1
    change (((f t).1,v.2),(f t).2) =
      (((f 0).1,v.2),(f 0).2) + t • ((((f 1).1,v.2),(f 1).2)-(((f 0).1,v.2),(f 0).2))
    have he : f t = f 0+t • (f 1-f 0) := ih v.1
    rw [he]
    simp

theorem coneFrameAt_affine (j : ℕ) (t : K) (i : Fin 3) (r : Fin 4) :
    coneFrameAt K j t i r = coneFrameAt K j 0 i r+
      t • (coneFrameAt K j 1 i r-coneFrameAt K j 0 i r) :=
  extendConeMap_affine K j t _

/-- At nonzero parameter all ordered frames are carried by the same equivalence. -/
theorem coneFamily_nonzero_orbit [CharZero K] (j : ℕ) (t : K) (ht : t ≠ 0) :
    OrbitRelated (p := 5) (H := ConeHyperplane K j × K) (V := ExteriorSquare.Coord K (5+(j+3)))
      (⨆ i, wedgePiece (Submodule.span K (range (coneFrameAt K j t i))) 4)
      (templateAt K 5 (j+3) .cone) := by
  apply OrbitRelated.trans _ (cone_template_raw K 0 j)
  apply OrbitRelated.symm
  refine ⟨extendConeEquiv K t ht j,?_⟩
  change (⨆ i, wedgePiece ((extendedConfiguration K 0 j).planes i) 4).map
    (exteriorPower.map 5 (extendConeEquiv K t ht j).toLinearMap) = _
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [RankCertificate.map_wedgePiece_equiv,← canonicalConeFrame_span K j i,Submodule.map_span,
    ← range_comp,extendConeEquiv_map]
  rfl

def limitFrameExt : (j : ℕ) → Fin 3 → Fin 3 → ConeHyperplane K j
  | 0 => fun i r => (limitFrame K i r,0)
  | j+1 => fun i r => (limitFrameExt j i r,0)

noncomputable def limitPlanesExt (j : ℕ) (i : Fin 3) : Submodule K (ConeHyperplane K j) :=
  Submodule.span K (range (limitFrameExt K j i))

theorem limitPlanesExt_zero (i : Fin 3) :
    limitPlanesExt K 0 i = (limitPlane K i).map (LinearMap.inl K _ K) := by
  rw [limitPlanesExt,limitPlane,Submodule.map_span,← range_comp]
  rfl

theorem limitPlanesExt_succ (j : ℕ) (i : Fin 3) :
    limitPlanesExt K (j+1) i = (limitPlanesExt K j i).map (LinearMap.inl K _ K) := by
  rw [limitPlanesExt,limitPlanesExt,Submodule.map_span,← range_comp]
  rfl

theorem coneHyperplane_finrank (j : ℕ) : finrank K (ConeHyperplane K j) = j+7 := by
  induction j with
  | zero =>
    change finrank K (Six K × K) = _
    rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Fintype.card_fin]
  | succ j ih =>
    change finrank K (ConeHyperplane K j × K) = _
    rw [Module.finrank_prod,Module.finrank_self,ih]

theorem limitPlanesExt_dim (j : ℕ) (i : Fin 3) : finrank K (limitPlanesExt K j i) = 3 := by
  induction j with
  | zero =>
    rw [limitPlanesExt_zero]
    exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans (limitPlane_dim K i)
  | succ j ih =>
    rw [limitPlanesExt_succ]
    exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans ih

noncomputable def limitRight (j : ℕ) : Submodule K (⋀[K]^4 (ConeHyperplane K j)) :=
  ⨆ i, wedgePiece (limitPlanesExt K j i) 3

theorem limitExtension_ranks (j : ℕ) :
    finrank K (limitRight K j) = 3*(j+4) ∧
      finrank K ↥(⨆ i, powerPiece (limitPlanesExt K j i) 3) = 3 := by
  induction j with
  | zero =>
    constructor
    · change finrank K ↥(⨆ i, wedgePiece (limitPlanesExt K 0 i) 3) = _
      have he : (⨆ i, wedgePiece (limitPlanesExt K 0 i) 3) =
          ⨆ i, wedgePiece ((limitPlane K i).map (LinearMap.inl K (Six K) K)) 3 :=
        iSup_congr fun i => congrArg (fun W : Submodule K (ConeHyperplane K 0) => wedgePiece W 3) (limitPlanesExt_zero K i)
      rw [he]
      calc
        _ = finrank K ↥(⨆ i, wedgePiece (limitPlane K i) 3) +
          finrank K ↥(⨆ i, powerPiece (limitPlane K i) 3) := finrank_wedgePiece_complement 3 _
        _ = _ := by rw [limitSeed_cone,limitSeed_radial]
    · have he : (⨆ i, powerPiece (limitPlanesExt K 0 i) 3) =
          ⨆ i, powerPiece ((limitPlane K i).map (LinearMap.inl K (Six K) K)) 3 :=
        iSup_congr fun i => congrArg (fun W : Submodule K (ConeHyperplane K 0) => powerPiece W 3) (limitPlanesExt_zero K i)
      rw [he]
      exact (finrank_powerPiece_complement 2 (limitPlane K)).trans (limitSeed_radial K)
  | succ j ih =>
    constructor
    · change finrank K ↥(⨆ i, wedgePiece (limitPlanesExt K (j+1) i) 3) = _
      have he : (⨆ i, wedgePiece (limitPlanesExt K (j+1) i) 3) =
          ⨆ i, wedgePiece ((limitPlanesExt K j i).map (LinearMap.inl K (ConeHyperplane K j) K)) 3 :=
        iSup_congr fun i => congrArg (fun W : Submodule K (ConeHyperplane K (j+1)) => wedgePiece W 3) (limitPlanesExt_succ K j i)
      rw [he]
      calc
        _ = finrank K (limitRight K j) + finrank K ↥(⨆ i, powerPiece (limitPlanesExt K j i) 3) :=
          finrank_wedgePiece_complement 3 _
        _ = _ := by rw [ih.1,ih.2]; omega
    · have he : (⨆ i, powerPiece (limitPlanesExt K (j+1) i) 3) =
          ⨆ i, powerPiece ((limitPlanesExt K j i).map (LinearMap.inl K (ConeHyperplane K j) K)) 3 :=
        iSup_congr fun i => congrArg (fun W : Submodule K (ConeHyperplane K (j+1)) => powerPiece W 3) (limitPlanesExt_succ K j i)
      rw [he]
      exact (finrank_powerPiece_complement 2 (limitPlanesExt K j)).trans ih.2

def headScale (i : Fin 3) : K := if i = 0 then -1 else if i = 1 then 2 else 1

theorem coneFrameAt_zero_head (j : ℕ) (i : Fin 3) :
    coneFrameAt K j 0 i 0 = headScale K i • ((0,1) : ConeHyperplane K j × K) := by
  induction j with
  | zero =>
    change baseConeMap K 0 (seedFrame K i 0) = headScale K i • ((0,1) : (Six K × K) × K)
    rw [baseConeMap_apply]
    fin_cases i <;> apply Prod.ext
    all_goals
      first
      | apply Prod.ext
        · funext l
          fin_cases l <;> norm_num [seedFrame,seedE,seedF,headScale,Pi.single_apply,
            Fin.ext_iff,Fin.castLE,Fin.natAdd,Pi.add_apply]
        · simp
      | norm_num [seedFrame,seedE,seedF,headScale,Pi.single_apply,
          Fin.ext_iff,Fin.castLE,Fin.natAdd,Pi.add_apply]
  | succ j ih =>
    change (((coneFrameAt K j 0 i 0).1,0),(coneFrameAt K j 0 i 0).2) = _
    rw [ih]
    simp
    rfl

theorem coneFrameAt_zero_tail (j : ℕ) (i r : Fin 3) :
    coneFrameAt K j 0 i r.succ = (limitFrameExt K j i r,0) := by
  induction j with
  | zero =>
    change baseConeMap K 0 (seedFrame K i r.succ) = ((limitFrame K i r,0),0)
    rw [baseConeMap_apply]
    fin_cases i <;> fin_cases r <;> apply Prod.ext
    all_goals
      first
      | apply Prod.ext
        · funext l
          fin_cases l <;> norm_num [seedFrame,seedE,seedF,Fin.succ,limitFrame,limitEntry,Pi.single_apply,
            Fin.ext_iff,Fin.castLE,Fin.natAdd,Pi.add_apply]
        · simp
      | norm_num [seedFrame,seedE,seedF,Fin.succ,limitFrame,limitEntry,Pi.single_apply,
          Fin.ext_iff,Fin.castLE,Fin.natAdd,Pi.add_apply]
  | succ j ih =>
    change (((coneFrameAt K j 0 i r.succ).1,0),(coneFrameAt K j 0 i r.succ).2) = _
    rw [ih]
    rfl

theorem coneFrameAt_zero_plane [CharZero K] (j : ℕ) (i : Fin 3) :
    Submodule.span K (range (coneFrameAt K j 0 i)) = outside (limitPlanesExt K j i) 0 := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    refine Fin.cases ?_ (fun l => ?_) r
    · rw [coneFrameAt_zero_head]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · rw [coneFrameAt_zero_tail]
      exact Submodule.mem_sup_left (Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self l)))
  · unfold outside
    refine sup_le ?_ ?_
    · rw [limitPlanesExt,Submodule.map_span,← range_comp]
      apply Submodule.span_le.mpr
      rintro _ ⟨r,rfl⟩
      exact Submodule.subset_span ⟨r.succ,coneFrameAt_zero_tail K j i r⟩
    · apply Submodule.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      have hn : headScale K i ≠ 0 := by fin_cases i <;> simp [headScale]
      have he := Submodule.subset_span (R := K) (mem_range_self 0 :
        coneFrameAt K j 0 i 0 ∈ range (coneFrameAt K j 0 i))
      rw [coneFrameAt_zero_head] at he
      have hm : ((0,1) : ConeHyperplane K j × K) ∈
          Submodule.span K (range (coneFrameAt K j 0 i)) := by
        simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using
          Submodule.smul_mem _ (headScale K i)⁻¹ he
      exact hm

theorem coneFamily_zero_product [CharZero K] (j : ℕ) :
    (⨆ i, wedgePiece (Submodule.span K (range (coneFrameAt K j 0 i))) 4) =
      ((⊥ : Submodule K (⋀[K]^5 (ConeHyperplane K j))).prod (limitRight K j)).map
        (join (H := ConeHyperplane K j) 4) := by
  simp only [coneFrameAt_zero_plane,limitRight]
  exact cone_common_line 3 (limitPlanesExt K j) (fun i => (limitPlanesExt_dim K j i).le)

end
end BDD.GeneralDegree.DegreeFive
