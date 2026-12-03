module

public import BDdGLeanFormalization.GeneralDegree.UnitConfiguration
import Mathlib.Tactic

/-! # Signed coordinate probes for the six-dimensional cone limit -/

open Module exteriorPower Set

namespace BDD.GeneralDegree.DegreeFive

@[expose] public section

abbrev Six (K : Type*) := Fin 6 → K

def limitEntry (p i : Fin 3) (j : Fin 6) : ℤ :=
  (if p ≠ 1 ∧ j.val = i.val then 1 else 0) +
  (if p ≠ 0 ∧ j.val = i.val+3 then 1 else 0)

def limitFrame (K : Type*) [Field K] (p : Fin 3) (i : Fin 3) : Six K :=
  fun j => limitEntry p i j

noncomputable def limitPlane (K : Type*) [Field K] (p : Fin 3) : Submodule K (Six K) :=
  Submodule.span K (range (limitFrame K p))

private def frameProbeIndex (p i : Fin 3) : Fin 6 :=
  if p = 1 then Fin.natAdd 3 i else Fin.castLE (by decide) i

private theorem frame_identity : ∀ p i j : Fin 3,
    limitEntry p i (frameProbeIndex p j) = if j = i then 1 else 0 := by decide +kernel

theorem limitPlane_dim (K : Type*) [Field K] (p : Fin 3) :
    finrank K (limitPlane K p) = 3 := by
  have h : LinearIndependent K (limitFrame K p) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h := congrFun ha (frameProbeIndex p j)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,limitFrame,frame_identity] at h
    simp_rw [apply_ite (Int.cast : ℤ → K),Int.cast_zero,Int.cast_one,mul_ite,mul_zero,mul_one] at h
    simpa [eq_comm] using h
  rw [limitPlane,finrank_span_eq_card h,Fintype.card_fin]

private def localDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n+1, A =>
    (List.ofFn fun j : Fin (n+1) =>
      (-1)^(j : ℕ)*A 0 j*localDet n (A.submatrix Fin.succ j.succAbove)).sum

private theorem localDet_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    localDet n A = A.det := by
  induction n with
  | zero => simp [localDet]
  | succ n ih =>
    rw [localDet, Matrix.det_succ_row_zero, List.sum_ofFn]
    simp_rw [ih]

private def coeff {n : ℕ} (rows : Fin n → Fin 6) (v : Fin n → (Fin 6 → ℤ)) : ℤ :=
  localDet n (Matrix.of fun i j => v i (rows j))

private noncomputable def probe (K : Type*) [Field K] {n : ℕ} (rows : Fin n → Fin 6) :
    Module.Dual K (⋀[K]^n (Six K)) :=
  pairingDual K (Six K) n (ιMulti K n (fun j => LinearMap.proj (R := K) (rows j)))

private theorem probe_apply (K : Type*) [Field K] {n : ℕ}
    (rows : Fin n → Fin 6) (v : Fin n → (Fin 6 → ℤ)) :
    probe K rows (ιMulti K n (fun i j => (v i j : K))) = (coeff rows v : K) := by
  simp only [probe,pairingDual_ιMulti_ιMulti,LinearMap.proj_apply,coeff,localDet_eq]
  exact ((Int.castRingHom K).map_det (Matrix.of fun i j => v i (rows j))).symm

private theorem independent_of_probes {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq I] (v : I → V) (P : I → Module.Dual K V)
    (h : ∀ p q, P p (v q) = if p = q then 1 else 0) : LinearIndependent K v := by
  let L := LinearMap.pi P
  apply LinearIndependent.of_comp L
  have he : L ∘ v = fun q => Pi.single q (1 : K) := by
    funext q p
    change P p (v q) = _
    rw [h,Pi.single_apply]
  rw [he]
  exact Pi.linearIndependent_single_one _ _

private def radialRow (p : Fin 3) : Fin 3 → Fin 6 :=
  ![![0,1,2],![3,4,5],![0,1,5]] p

private def radialCoeff (p q : Fin 3) : ℤ := coeff (radialRow p) (limitEntry q)

private def radialIdentity (p q : Fin 3) : Prop :=
  radialCoeff p q - (if p = 2 then 0 else 1)*radialCoeff 2 q = if p = q then 1 else 0

private instance (p q : Fin 3) : Decidable (radialIdentity p q) := Int.decEq _ _
private theorem radial_identities : ∀ p q, radialIdentity p q := by decide +kernel

private abbrev Label := Fin 3 × Fin 3

private def coneRow (p : Label) : Fin 4 → Fin 6 :=
  ![![![0,1,2,3],![0,1,2,4],![0,1,2,5]],
    ![![0,3,4,5],![1,3,4,5],![2,3,4,5]],
    ![![0,2,3,4],![0,1,4,5],![1,2,3,5]]] p.1 p.2

private def lastIndex (p : Label) : Fin 6 :=
  if p.1 = 1 then Fin.castLE (by decide) p.2 else Fin.natAdd 3 p.2

private def coneEntry (p : Label) : Fin 4 → (Fin 6 → ℤ) :=
  Fin.lastCases (fun j => if j = lastIndex p then 1 else 0) (limitEntry p.1)

private def coneCoeff (p q : Label) : ℤ := coeff (coneRow p) (coneEntry q)

private def coneSign (j : Fin 3) : ℤ := if j = 1 then -1 else 1

private def coneIdentity (p q : Label) : Prop :=
  (if p.1 = 2 then coneSign p.2*coneCoeff p q else
    (if p.1 = 0 then 1 else -1)*(coneCoeff p q-coneSign p.2*coneCoeff (2,p.2) q)) =
    if p = q then 1 else 0

private instance (p q : Label) : Decidable (coneIdentity p q) := Int.decEq _ _
set_option maxRecDepth 8000 in
private theorem cone_identities : ∀ p q, coneIdentity p q := by decide +kernel

private theorem radial_independent (K : Type*) [Field K] :
    LinearIndependent K (fun p => ιMulti K 3 (limitFrame K p)) := by
  let P (p : Fin 3) := probe K (radialRow p) -
    (if p = 2 then (0:K) else 1) • probe K (radialRow 2)
  apply independent_of_probes _ P
  intro p q
  have he := congrArg (Int.cast : ℤ → K) (radial_identities p q)
  change (↑(radialCoeff p q - (if p = 2 then 0 else 1)*radialCoeff 2 q) : K) = _ at he
  have h r : probe K (radialRow r) (ιMulti K 3 (limitFrame K q)) = (radialCoeff r q : K) :=
    probe_apply K _ (limitEntry q)
  by_cases hp : p = 2 <;> simpa [P,h,hp,apply_ite (Int.cast : ℤ → K),smul_eq_mul] using he

private def coneFrame (K : Type*) [Field K] (p : Label) : Fin 4 → Six K :=
  fun i j => coneEntry p i j

private theorem cone_independent (K : Type*) [Field K] :
    LinearIndependent K (fun p => ιMulti K 4 (coneFrame K p)) := by
  let P (p : Label) :=
    if p.1 = 2 then (coneSign p.2 : K) • probe K (coneRow p) else
      (if p.1 = 0 then (1 : K) else -1) •
        (probe K (coneRow p) - (coneSign p.2 : K) • probe K (coneRow (2,p.2)))
  apply independent_of_probes _ P
  intro p q
  have he := congrArg (Int.cast : ℤ → K) (cone_identities p q)
  change (↑(if p.1 = 2 then coneSign p.2*coneCoeff p q else
    (if p.1 = 0 then 1 else -1)*(coneCoeff p q-coneSign p.2*coneCoeff (2,p.2) q)) : K) = _ at he
  have h r : probe K (coneRow r) (ιMulti K 4 (coneFrame K q)) = (coneCoeff r q : K) :=
    probe_apply K _ (coneEntry q)
  by_cases hp : p.1 = 2 <;> by_cases hz : p.1 = 0 <;>
    simpa [P,h,hp,hz,apply_ite (Int.cast : ℤ → K),smul_eq_mul] using he

private theorem finrank_three_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Fin 3 → Submodule K V) (d : ℕ)
    (hd : ∀ i, finrank K (S i) = d) : finrank K ↥(⨆ i, S i) ≤ 3*d := by
  rw [iSup_fin_three]
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (S 0) (S 1)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (S 0 ⊔ S 1) (S 2)
  simp only [hd] at h₁ h₂
  omega

theorem limitSeed_radial (K : Type*) [Field K] :
    finrank K ↥(⨆ i, powerPiece (limitPlane K i) 3) = 3 := by
  apply le_antisymm (finrank_three_le _ 1 (fun i => finrank_radial _ (limitPlane_dim K i)))
  have h := finrank_span_eq_card (radial_independent K)
  rw [Fintype.card_fin] at h
  apply h.ge.trans
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  apply Submodule.mem_iSup_of_mem p
  rw [powerPiece_eq_range]
  let f (i : Fin 3) : limitPlane K p := ⟨limitFrame K p i,Submodule.subset_span (mem_range_self i)⟩
  exact ⟨ιMulti K 3 f,map_apply_ιMulti _ _⟩

theorem limitSeed_cone (K : Type*) [Field K] :
    finrank K ↥(⨆ i, wedgePiece (limitPlane K i) 3) = 9 := by
  apply le_antisymm (finrank_three_le _ 3 (fun i => by
    rw [finrank_cone _ (limitPlane_dim K i),Module.finrank_pi,Fintype.card_fin]))
  have h := finrank_span_eq_card (cone_independent K)
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  apply h.ge.trans
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  apply Submodule.mem_iSup_of_mem p.1
  let f : Fin 4 → Six K := Fin.lastCases 0 (limitFrame K p.1)
  have hf : Submodule.span K (range f) = limitPlane K p.1 := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [show f (Fin.last 3) = 0 from Fin.lastCases_last]
        exact Submodule.zero_mem _
      · rw [show f i.castSucc = limitFrame K p.1 i from Fin.lastCases_castSucc i]
        exact Submodule.subset_span (mem_range_self i)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i.castSucc,Fin.lastCases_castSucc i⟩
  rw [← hf,wedgePiece_eq_span_replacements]
  apply Submodule.subset_span
  refine ⟨(Fin.last 3,fun j => if j = lastIndex p then 1 else 0),?_⟩
  apply congrArg (ιMulti K 4)
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Function.update_self]
    funext j
    change (if j = lastIndex p then (1:K) else 0) =
      ((Fin.lastCases (fun j => if j = lastIndex p then (1:ℤ) else 0)
         (limitEntry p.1) (Fin.last 3) j : ℤ) : K)
    rw [Fin.lastCases_last]
    split <;> simp
  · rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
    rw [show f i.castSucc = limitFrame K p.1 i from Fin.lastCases_castSucc i]
    funext j
    change (limitEntry p.1 i j : K) = (Fin.lastCases _ (limitEntry p.1) i.castSucc j : ℤ)
    rw [Fin.lastCases_castSucc]

end
end BDD.GeneralDegree.DegreeFive
