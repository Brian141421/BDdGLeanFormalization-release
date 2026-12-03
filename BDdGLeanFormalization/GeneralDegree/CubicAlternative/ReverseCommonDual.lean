module

public import BDdGLeanFormalization.GeneralDegree.Multiway.CommonFiltration
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ReverseEnhancement
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer Reverse

@[expose] public section

universe u

variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

/-- Linear images of filtered wedges retain the distinguished factors. -/
theorem map_degreeFiltration_le (f : H →ₗ[K] V) (A : Submodule K H) {q i : ℕ} (hi : i ≤ q) :
    (degreeFiltration A q i).map (exteriorPower.map q f) ≤ degreeFiltration (A.map f) q i := by
  rw [degreeFiltration, ite_eq_left hi, degreeFiltration, ite_eq_left hi]
  rintro _ ⟨x,hx,rfl⟩
  change _ ∈ supportFiltration A i (q-i) at hx
  change _ ∈ supportFiltration (A.map f) i (q-i)
  change ((exteriorPower.map q f x : ⋀[K]^q V) : ExteriorAlgebra K V) ∈
    supportFiltration (A.map f) i (q-i)
  rw [coe_map]
  have hx' : (x : ExteriorAlgebra K H) ∈ supportFiltration A i (q-i) := hx
  have hm := Submodule.mem_map_of_mem (f := (ExteriorAlgebra.map f).toLinearMap) hx'
  rw [supportFiltration, Submodule.map_mul, embeddedPower_map] at hm
  have inc : (⋀[K]^(q-i) H).map (ExteriorAlgebra.map f).toLinearMap ≤ ⋀[K]^(q-i) V := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [coe_map, AlgHom.toLinearMap_apply] using (exteriorPower.map (q-i) f ⟨x,hx⟩).property
  exact mul_le_mul' le_rfl inc hm

/-- Monotonicity in the distinguished factor of the filtration. -/
theorem degreeFiltration_mono_of_le {A B : Submodule K H} (h : A ≤ B) {q i : ℕ} (hi : i ≤ q) :
    degreeFiltration A q i ≤ degreeFiltration B q i := by
  rw [degreeFiltration,ite_eq_left hi,degreeFiltration,ite_eq_left hi]
  apply Submodule.comap_mono
  unfold supportFiltration embeddedPower
  exact mul_le_mul' (pow_le_pow_left' (Submodule.map_mono h) i) le_rfl

/-- The factor left after forgetting all inserted common coordinates. -/
def forgetCommon : (n : ℕ) → Coordinates K H n →ₗ[K] H
  | 0 => LinearMap.id
  | n+1 => (forgetCommon n).comp (LinearMap.fst K _ K)

/-- The base inclusion before adding the independent common coordinates. -/
def includeCommon : (n : ℕ) → H →ₗ[K] Coordinates K H n
  | 0 => LinearMap.id
  | n+1 => (LinearMap.inl K _ K).comp (includeCommon n)

theorem forgetCommon_includeCommon (n : ℕ) :
    (forgetCommon (K := K) (H := H) n).comp (includeCommon n) = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun ih x

theorem commonFactor_le_ker_forgetCommon (n : ℕ) :
    commonFactor K H n ≤ LinearMap.ker (forgetCommon n) := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    change outside (commonFactor K H n) 0 ≤ _
    unfold outside
    apply sup_le
    · rintro _ ⟨x,hx,rfl⟩
      exact ih hx
    · change K ∙ ((0,1) : Coordinates K H n × K) ≤
          LinearMap.ker ((forgetCommon n).comp (LinearMap.fst K (Coordinates K H n) K))
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        ((forgetCommon (K := K) (H := H) n).map_zero)

variable [FiniteDimensional K H] {s k c : ℕ} {S : RankedTuple K H s k c}

theorem includeCommon_planes (n : ℕ) (i : Fin s) :
    (S.planes i).map (includeCommon n) ≤ (S.common n).planes i := by
  induction n with
  | zero => exact (Submodule.map_id _).le
  | succ n ih =>
    change (S.planes i).map ((LinearMap.inl K _ K).comp (includeCommon n)) ≤
      outside ((S.common n).planes i) 0
    rw [Submodule.map_comp]
    exact (Submodule.map_mono ih).trans le_sup_left

omit [FiniteDimensional K H] in
private theorem dualMap_annihilator_le {U : Submodule K H} {A : Submodule K V}
    (i : H →ₗ[K] V) (inc : U.map i ≤ A) :
    A.dualAnnihilator.map i.dualMap ≤ U.dualAnnihilator := by
  rintro _ ⟨φ,hφ,rfl⟩
  apply Submodule.mem_dualAnnihilator _ |>.mpr
  intro x hx
  exact (Submodule.mem_dualAnnihilator _ |>.mp hφ) _ (inc (Submodule.mem_map_of_mem hx))

omit [FiniteDimensional K H] in
private theorem power_mono {A B : Submodule K H} (h : A ≤ B) (p : ℕ) :
    powerPiece A p ≤ powerPiece B p := by
  rw [powerPiece_eq_range,powerPiece_eq_range]
  let i : A →ₗ[K] B := Submodule.inclusion h
  have eq : exteriorPower.map p A.subtype =
      (exteriorPower.map p B.subtype).comp (exteriorPower.map p i) :=
    exteriorPower.map_comp (n := p) i B.subtype
  rw [eq]
  exact LinearMap.range_comp_le_range _ _

set_option maxHeartbeats 850000 in
/-- Removing the common factors before complementary duality leaves a
supported cubic right subsystem in the dual of the two-motion base. -/
theorem reverse_common_dual_in_local (P : PairFamily S) (f : ℕ)
    (dim : finrank K (((Coordinates K H f) × K) × K) = k+f+2+3)
    (vol : (⋀[K]^(finrank K (((Coordinates K H f) × K) × K))
      (((Coordinates K H f) × K) × K)) ≃ₗ[K] K) :
    let V := ((Coordinates K H f × K) × K)
    let B := ((H × K) × K)
    let p : V →ₗ[K] B := ((forgetCommon f).prodMap LinearMap.id).prodMap LinearMap.id
    let Q := ((P.common f).enhancement (reverseDirections (n := 2) (by decide))).map
      (exteriorPower.map (k+f+2) (splitTwo (K := K) (H := Coordinates K H f)).toLinearMap)
    let Z := (LinearMap.inl K (H×K) K).range
    let W (j : Fin s) := (S.addComplement.planes j).map (LinearMap.inl K (H×K) K)
    Q.map (complementDuality vol dim.symm).toLinearMap ≤
      ((degreeFiltration Z.dualAnnihilator 3 1) ⊔ ⨆ j, powerPiece (W j).dualAnnihilator 3).map
        (exteriorPower.map 3 p.dualMap) := by
  dsimp only
  let V := ((Coordinates K H f × K) × K)
  let B := ((H × K) × K)
  let p : V →ₗ[K] B := ((forgetCommon f).prodMap LinearMap.id).prodMap LinearMap.id
  let i : B →ₗ[K] V := ((includeCommon f).prodMap LinearMap.id).prodMap LinearMap.id
  let E := splitTwo (K := K) (H := Coordinates K H f)
  let Q := ((P.common f).enhancement (reverseDirections (n := 2) (by decide))).map
    (exteriorPower.map (k+f+2) E.toLinearMap)
  let D := complementDuality vol dim.symm
  let pQ := Q.map D.toLinearMap
  let A := ((commonFactor K H f).map (LinearMap.inl K _ (Fin 2 → K))).map E.toLinearMap
  let Z := (LinearMap.inl K (H×K) K).range
  let W (j : Fin s) := (S.addComplement.planes j).map (LinearMap.inl K (H×K) K)
  let Z' := (LinearMap.inl K (Coordinates K H f × K) K).range
  let W' (j : Fin s) := ((S.common f).addComplement.planes j).map
    (LinearMap.inl K (Coordinates K H f × K) K)
  have pi : p.comp i = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨⟨x,a⟩,b⟩
    exact congrArg (fun y : H => ((y,a),b)) (LinearMap.congr_fun (forgetCommon_includeCommon f) x)
  have hA : finrank K A = f := by
    rw [E.finrank_map_eq,← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq,
      commonFactor_finrank]
  have hker : A = LinearMap.ker p := by
    have le : A ≤ LinearMap.ker p := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      change ((forgetCommon f x,0),0) = 0
      rw [show forgetCommon f x = 0 from commonFactor_le_ker_forgetCommon f hx]
      rfl
    apply Submodule.eq_of_le_of_finrank_le le
    have surj : Function.Surjective p := fun x => ⟨i x,LinearMap.congr_fun pi x⟩
    have dv : finrank K V = finrank K H + f + 2 := by
      rw [Module.finrank_prod,Module.finrank_prod,finrank_self]
      have ec := (splitComplement (K := K) (H := H) f).finrank_eq
      rw [Module.finrank_prod,ExteriorSquare.finrank_coord] at ec
      omega
    have dV : finrank K V = k+f+2+3 := dim
    have db : finrank K B = k+5 := by
      rw [Module.finrank_prod,Module.finrank_prod,finrank_self]
      omega
    have ed := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,dV,db] at ed
    rw [hA]
    have ek : finrank K p.ker = f := by omega
    exact ek.le
  have hQ : Q ≤ degreeFiltration A (k+f+2) f :=
    (Submodule.map_mono (P.enhancement_common_support (reverseDirections (n := 2) (by decide)) f)).trans
      (map_degreeFiltration_le E.toLinearMap _ (by omega))
  have pAn : pQ ≤ powerPiece A.dualAnnihilator 3 := by
    have h := Submodule.map_mono (f := D.toLinearMap) hQ
    rw [map_degreeFiltration_complementDuality,hA,show 3+f-f=3 by omega,degreeFiltration_self] at h
    exact h
  have pBlock : pQ ≤ degreeFiltration Z'.dualAnnihilator 3 1 ⊔
      ⨆ j, powerPiece (W' j).dualAnnihilator 3 := by
    have h := Submodule.map_mono (f := D.toLinearMap) (enhancement_le_firstBlock (P.common f))
    rw [firstBlock_eq_powers_cones,Submodule.map_sup,Submodule.map_iSup] at h
    have dz : finrank K Z' = k+f+2+2 := by
      rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective]
      have eq := dim
      rw [Module.finrank_prod,finrank_self] at eq
      omega
    have zEq : (powerPiece Z' (k+f+2)).map D.toLinearMap = degreeFiltration Z'.dualAnnihilator 3 1 := by
      rw [← degreeFiltration_self, map_degreeFiltration_complementDuality, dz]
      congr 1
      omega
    change pQ ≤ (powerPiece Z' (k+f+2)).map D.toLinearMap ⊔
      ⨆ j, (wedgePiece (W' j) (k+f+1)).map D.toLinearMap at h
    rw [zEq] at h
    refine h.trans (sup_le_sup_left (iSup_mono fun j => ?_) _)
    have wd : finrank K (W' j) = k+f+1 := by
      rw [← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq,
        RankedTuple.plane_dim]
    exact (map_cone_complementDuality vol dim.symm _ wd).le
  have zIncl : Z.map i ≤ Z' := by
    rintro _ ⟨_,⟨⟨x,a⟩,rfl⟩,rfl⟩
    exact ⟨(includeCommon f x,a),rfl⟩
  have wIncl (j : Fin s) : (W j).map i ≤ W' j := by
    have incl := includeCommon_planes (S := S) f j
    change (((S.planes j).map (LinearMap.inl K H K)).map
      (LinearMap.inl K (H×K) K)).map i ≤ _
    rw [← Submodule.map_comp,← Submodule.map_comp]
    have eq : (i.comp (LinearMap.inl K (H×K) K)).comp (LinearMap.inl K H K) =
        ((LinearMap.inl K (Coordinates K H f × K) K).comp
          (LinearMap.inl K (Coordinates K H f) K)).comp (includeCommon f) := rfl
    rw [eq,Submodule.map_comp,Submodule.map_comp]
    exact Submodule.map_mono (Submodule.map_mono incl)
  let R := degreeFiltration Z.dualAnnihilator 3 1 ⊔ ⨆ j, powerPiece (W j).dualAnnihilator 3
  have proj : pQ.map (exteriorPower.map 3 i.dualMap) ≤ R := by
    have le := Submodule.map_mono (f := exteriorPower.map 3 i.dualMap) pBlock
    rw [Submodule.map_sup,Submodule.map_iSup] at le
    apply le.trans
    apply sup_le_sup
    · exact (map_degreeFiltration_le _ _ (by decide)).trans
        (degreeFiltration_mono_of_le (dualMap_annihilator_le i zIncl) (by decide))
    · apply iSup_mono
      intro j
      rw [powerPiece_map_linear]
      exact power_mono (dualMap_annihilator_le i (wIncl j)) _
  have range : A.dualAnnihilator ≤ LinearMap.range p.dualMap := by
    intro φ hφ
    refine ⟨i.dualMap φ,?_⟩
    apply LinearMap.ext
    intro x
    change φ (i (p x)) = φ x
    have ha : x-i (p x) ∈ A := by
      rw [hker]
      change p (x-i (p x)) = 0
      rw [map_sub,show p (i (p x)) = p x from LinearMap.congr_fun pi (p x),sub_self]
    have hz := (Submodule.mem_dualAnnihilator _ |>.mp hφ) _ ha
    rw [map_sub,sub_eq_zero] at hz
    exact hz.symm
  have hspan : pQ ≤ LinearMap.range (exteriorPower.map 3 p.dualMap) :=
    pAn.trans ((power_mono range 3).trans_eq (ThreePlane.powerPiece_range ..))
  intro x hx
  obtain ⟨y,rfl⟩ := hspan hx
  refine ⟨y,proj ?_,rfl⟩
  have h := Submodule.mem_map_of_mem (f := exteriorPower.map 3 i.dualMap) hx
  have dualpi : i.dualMap.comp p.dualMap = LinearMap.id := by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    exact congrArg φ (LinearMap.congr_fun pi x)
  change ((exteriorPower.map 3 i.dualMap).comp (exteriorPower.map 3 p.dualMap)) y ∈ _ at h
  rwa [← exteriorPower.map_comp,dualpi,exteriorPower.map_id,LinearMap.id_apply] at h

end
end BDD.GeneralDegree.CubicAlternative
