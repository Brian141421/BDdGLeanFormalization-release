module

public import BDdGLeanFormalization.Trivector.OrdinaryStep
public import BDdGLeanFormalization.Rank.ExteriorSigns

/-! # Generic normal forms in exterior degree three -/

open Module exteriorPower Set PolynomialRank MvPolynomial

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K]

/-- Tangent ranks depend only on the plane spans up to a common ambient equivalence. -/
theorem frameRank_of_equiv_spans {n r : ℕ}
    (v w : Fin r → Frame K (Fin n)) (g : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (hg : ∀ i, (Submodule.span K (Set.range (v i))).map g.toLinearMap =
      Submodule.span K (Set.range (w i))) :
    (frameMatrix v).rank = (frameMatrix w).rank := by
  rw [rank_frameMatrix, rank_frameMatrix]
  have he : (tangentSpan v).map (exteriorPower.map 3 g.toLinearMap) = tangentSpan w := by
    rw [tangentSpan, tangentSpan, Submodule.map_iSup]
    apply iSup_congr
    intro i
    rw [RankCertificate.map_wedgePiece_equiv, hg i]
  exact (Submodule.equivMapOfInjective _ (map_injective_field g.injective) _).finrank_eq.trans
    (congrArg (fun S : Submodule K (⋀[K]^3 (Fin n → K)) => finrank K S) he)

abbrev Blocks9 := Fin 3 × Fin 3

def blockLabel9 : Blocks9 ≃ Fin 9 := finProdFinEquiv

def firstBlock9 (i : Fin 3) : Fin 4 := i.castSucc

/-- A standard frame in one of the three coordinate blocks. -/
def standardBlock9 (i j : Fin 3) : Fin 9 → K :=
  Pi.single (blockLabel9 (i,j)) 1

/-- Three coordinate planes followed by the diagonal plane. -/
noncomputable def standard9 : Fin 4 → Frame K (Fin 9) :=
  Fin.lastCases (fun j => ∑ i : Fin 3, standardBlock9 i j) standardBlock9

@[simp] theorem standard9_first (i : Fin 3) : standard9 (K := K) (firstBlock9 i) = standardBlock9 i :=
  Fin.lastCases_castSucc i

@[simp] theorem standard9_last : standard9 (K := K) 3 = fun j => ∑ i : Fin 3, standardBlock9 i j :=
  Fin.lastCases_last

/-- Replace one of the first three planes by the fourth, if a block is specified. -/
def selected9 (q : Option (Fin 3)) (v : Fin 4 → Frame K (Fin 9)) (p : Blocks9) : Fin 9 → K :=
  if some p.1 = q then v 3 p.2 else v (firstBlock9 p.1) p.2

private theorem selected9_standard_independent (q : Option (Fin 3)) :
    LinearIndependent K (selected9 q (standard9 (K := K))) := by
  let a := blockLabel9
  have hsingle (p : Blocks9) (i j : Fin 3) :
      standardBlock9 (K := K) p.1 p.2 (a (i,j)) = if p.1=i ∧ p.2=j then 1 else 0 := by
    change (Pi.single (M := fun _ : Fin 9 => K) (a p) 1) (a (i,j)) = _
    have he : a (i,j) = a p ↔ p.1=i ∧ p.2=j := by
      constructor
      · intro h
        have h' := (a.injective h).symm
        exact ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩
      · intro h
        exact congrArg a (Prod.ext h.1 h.2).symm
    simp only [Pi.single_apply, he]
  have hcoord (p : Blocks9) (i j : Fin 3) :
      selected9 q standard9 p (a (i,j)) =
        if p.2 = j ∧ (some p.1 = q ∨ p.1 = i) then 1 else (0 : K) := by
    unfold selected9
    by_cases h : some p.1 = q
    · rw [ite_eq_left h, standard9_last]
      change (∑ l : Fin 3, standardBlock9 (K := K) l p.2) (a (i,j)) = _
      rw [Finset.sum_apply]
      change (∑ l : Fin 3, standardBlock9 (K := K) (l,p.2).1 (l,p.2).2 (a (i,j))) = _
      simp only [h, true_or, and_true]
      have hs (l : Fin 3) : standardBlock9 (K := K) l p.2 (a (i,j)) =
          (if l=i ∧ p.2=j then 1 else 0) := hsingle (l,p.2) i j
      simp_rw [hs]
      by_cases hj : p.2=j <;> simp [hj]
    · rw [ite_eq_right h, standard9_first, hsingle]
      simp only [h, false_or, and_comm]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  have he (i j : Fin 3) :
      (∑ k : Blocks9, c k * (if k.2=j ∧ (some k.1=q ∨ k.1=i) then 1 else 0)) = 0 := by
    have h := congrFun hc (a (i,j))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hcoord] using h
  have hx (i j : Fin 3) : (∑ l : Fin 3, if some l=q ∨ l=i then c (l,j) else 0) = 0 := by
    have h := he i j
    rw [Fintype.sum_prod_type] at h
    simp only [mul_ite, mul_one, mul_zero] at h
    have h' (l : Fin 3) :
        (∑ k : Fin 3, if k=j ∧ (some l=q ∨ l=i) then c (l,k) else 0) =
          if some l=q ∨ l=i then c (l,j) else 0 := by
      by_cases hh : some l=q ∨ l=i <;> simp [hh]
    simpa only [h'] using h
  rcases p with ⟨i,j⟩
  cases q with
  | none => simpa using hx i j
  | some d =>
    have hzero : c (d,j) = 0 := by simpa using hx d j
    by_cases h : i=d
    · simpa [h] using hzero
    · have hx' := hx i j
      have he' (l : Fin 3) : (if some l=some d ∨ l=i then c (l,j) else 0) =
          if l=i then c (l,j) else 0 := by
        by_cases h' : l=i
        · simp [h']
        · by_cases hd : l=d <;> simp [h', hd, hzero]
      simpa only [he', Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hx'

theorem generic_normal9_conditions :
    Generic (fun x : Fin 4 × Fin 3 × Fin 9 → K =>
      ∀ q : Option (Fin 3), LinearIndependent K (selected9 q (patternFrame fullPattern x))) := by
  apply Generic.forall_fintype
  intro q
  let A : Matrix (Fin 9) Blocks9 (MvPolynomial (Fin 4 × Fin 3 × Fin 9) K) :=
    Matrix.of fun j i => X (if some i.1=q then 3 else firstBlock9 i.1, i.2,j)
  have he (x : Fin 4 × Fin 3 × Fin 9 → K) :
      (A.map (eval x)).col = selected9 q (patternFrame fullPattern x) := by
    funext p j
    change eval x (X (if some p.1=q then 3 else firstBlock9 p.1,p.2,j)) = _
    by_cases h : some p.1=q <;> simp [selected9, patternFrame, fullPattern, h]
  refine (generic_independent_columns A ?_).mono fun x hx => (he x) ▸ hx
  let x : Fin 4 × Fin 3 × Fin 9 → K := fun p => standard9 p.1 p.2.1 p.2.2
  refine ⟨x, ?_⟩
  rw [he]
  exact selected9_standard_independent q

/-- Restriction to one block of the adapted coordinate representation. -/
noncomputable def projectBlock9 (b : Basis Blocks9 K (Fin 9 → K)) (i : Fin 3) :
    (Fin 9 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi fun j => b.coord (i,j)

theorem projectBlock9_ker (b : Basis Blocks9 K (Fin 9 → K)) (i : Fin 3) :
    (projectBlock9 b i).ker = coordinateSpan b {p | p.1 ≠ i} := by
  ext v
  rw [LinearMap.mem_ker, coordinateSpan, Basis.mem_span_image]
  constructor
  · intro h p hp he
    have hh := congrFun h p.2
    change b.repr v (i,p.2) = 0 at hh
    exact (Finsupp.mem_support_iff.mp hp) (by rwa [← he] at hh)
  · intro h
    funext j
    change b.repr v (i,j) = 0
    by_contra hn
    exact (h (Finsupp.mem_support_iff.mpr hn)) rfl

private theorem independent_projected9 (v : Fin 4 → Frame K (Fin 9))
    (b : Basis Blocks9 K (Fin 9 → K))
    (hb : ∀ i j, b (i,j) = v (firstBlock9 i) j)
    (h : ∀ i : Fin 3, LinearIndependent K (selected9 (some i) v)) (i : Fin 3) :
    LinearIndependent K (projectBlock9 b i ∘ v 3) := by
  let S : Set Blocks9 := {p | p.1=i}
  let T : Set Blocks9 := {p | p.1≠i}
  let g := selected9 (some i) v
  have hdis : Disjoint S T := Set.disjoint_left.mpr fun _ hs ht => ht hs
  have hU : g '' S = Set.range (v 3) := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.2, by simp [g, selected9, show p.1=i from hp]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨(i,j),rfl,by simp [g,selected9]⟩
  have hT : g '' T = b '' T := by
    apply Set.image_congr
    rintro ⟨p,j⟩ hp
    simp [g, selected9, show p≠i from hp, hb]
  have hd := (h i).disjoint_span_image hdis
  change Disjoint (Submodule.span K (g '' S)) (Submodule.span K (g '' T)) at hd
  rw [hU, hT] at hd
  have hin : LinearIndependent K (v 3) := by
    have he : g ∘ (fun j : Fin 3 => (i,j)) = v 3 := funext fun j => by simp [g,selected9]
    rw [← he]
    exact (h i).comp _ (fun _ _ e => congrArg Prod.snd e)
  apply ((projectBlock9 b i).linearIndependent_iff_of_disjoint ?_).mpr hin
  rw [projectBlock9_ker]
  exact hd

/-- Change coordinates independently within each block. -/
noncomputable def changeBlocks9 (d : Fin 3 → Basis (Fin 3) K (Fin 3 → K)) :
    (Blocks9 → K) ≃ₗ[K] (Blocks9 → K) where
  toFun x p := (d p.1).equivFun.symm (fun j => x (p.1,j)) p.2
  invFun x p := (d p.1).equivFun (fun j => x (p.1,j)) p.2
  left_inv x := by
    funext ⟨i,j⟩
    change (d i).equivFun ((d i).equivFun.symm (fun l => x (i,l))) j = _
    rw [LinearEquiv.apply_symm_apply]
  right_inv x := by
    funext ⟨i,j⟩
    change (d i).equivFun.symm ((d i).equivFun (fun l => x (i,l))) j = _
    rw [LinearEquiv.symm_apply_apply]
  map_add' x y := by
    funext p
    exact congrFun (map_add (d p.1).equivFun.symm (fun j => x (p.1,j)) (fun j => y (p.1,j))) p.2
  map_smul' k x := by
    funext p
    exact congrFun (map_smul (d p.1).equivFun.symm k (fun j => x (p.1,j))) p.2

/-- The open four-plane locus admits the diagonal normal form. -/
theorem normal_form9 (v : Fin 4 → Frame K (Fin 9))
    (h : ∀ q, LinearIndependent K (selected9 q v)) :
    ∃ g : (Fin 9 → K) ≃ₗ[K] (Fin 9 → K), ∀ i,
      (Submodule.span K (Set.range (standard9 i))).map g.toLinearMap =
        Submodule.span K (Set.range (v i)) := by
  let b := basisOfLinearIndependentOfCardEqFinrank (h none) (by simp)
  have hb (i j : Fin 3) : b (i,j) = v (firstBlock9 i) j := by
    change basisOfLinearIndependentOfCardEqFinrank (h none) _ (i,j) = _
    simp [selected9]
  let d (i : Fin 3) := basisOfLinearIndependentOfCardEqFinrank
    (independent_projected9 v b hb (fun i => h (some i)) i) (by simp)
  have hd (i j : Fin 3) : d i j = projectBlock9 b i (v 3 j) := by
    change basisOfLinearIndependentOfCardEqFinrank _ _ j = _
    simp [Function.comp_def]
  let b₀ := (Pi.basisFun K (Fin 9)).reindex blockLabel9.symm
  have hb₀ (i j : Fin 3) : b₀ (i,j) = standardBlock9 i j := by
    simp [b₀, Basis.reindex_apply, standardBlock9, Pi.basisFun_apply]
  let e := b.equivFun.trans ((changeBlocks9 d).trans b.equivFun.symm)
  let g := b₀.equivFun.trans ((changeBlocks9 d).trans b.equivFun.symm)
  have hx (i j : Fin 3) : g (standardBlock9 i j) = e (b (i,j)) := by
    rw [← hb₀]
    change b.equivFun.symm (changeBlocks9 d (b₀.equivFun (b₀ (i,j)))) =
      b.equivFun.symm (changeBlocks9 d (b.equivFun (b (i,j))))
    have hs (b : Basis Blocks9 K (Fin 9 → K)) :
        b.equivFun (b (i,j)) = Pi.single (i,j) 1 := by
      rw [← Basis.equivFun_symm_single, LinearEquiv.apply_symm_apply]
    rw [hs b₀, hs b]
  have hcoords (i j : Fin 3) (p : Blocks9) :
      b.equivFun (e (b (i,j))) p = if p.1=i then (d i j) p.2 else 0 := by
    change b.equivFun (b.equivFun.symm (changeBlocks9 d (b.equivFun (b (i,j))))) p = _
    rw [LinearEquiv.apply_symm_apply]
    have hs : b.equivFun (b (i,j)) = Pi.single (i,j) 1 := by
      rw [← Basis.equivFun_symm_single, LinearEquiv.apply_symm_apply]
    rw [hs]
    change (d p.1).equivFun.symm (fun l => Pi.single (M := fun _ : Blocks9 => K) (i,j) 1 (p.1,l)) p.2 = _
    by_cases hp : p.1=i
    · have hvec : (fun l => Pi.single (M := fun _ : Blocks9 => K) (i,j) 1 (p.1,l)) = Pi.single j 1 := by
        funext l
        simp [Pi.single_apply, Prod.mk.injEq, hp]
      rw [ite_eq_left hp, hvec, show d p.1 = d i from congrArg d hp, Basis.equivFun_symm_single]
    · have hvec : (fun l => Pi.single (M := fun _ : Blocks9 => K) (i,j) 1 (p.1,l)) = 0 := by
        funext l
        simp [Prod.mk.injEq, Ne.symm hp]
      rw [ite_eq_right hp, hvec, map_zero]
      rfl
  refine ⟨g, ?_⟩
  intro i
  refine Fin.lastCases (motive := fun q => (Submodule.span K (Set.range (standard9 q))).map
    g.toLinearMap = Submodule.span K (Set.range (v q))) ?_ (fun p => ?_) i
  · rw [show Fin.last 3 = (3 : Fin 4) from rfl, standard9_last, Submodule.map_span, ← Set.range_comp]
    congr 1
    apply congrArg Set.range
    funext j
    change g (∑ i : Fin 3, standardBlock9 i j) = v 3 j
    rw [map_sum]
    apply b.equivFun.injective
    funext p
    simp only [map_sum, Finset.sum_apply, hx, hcoords, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hd]
    rfl
  · rw [show p.castSucc = firstBlock9 p from rfl, standard9_first, Submodule.map_span, ← Set.range_comp]
    have hp : Submodule.span K (Set.range (v (firstBlock9 p))) =
        coordinateSpan b {i | i.1=p} := by
      unfold coordinateSpan
      congr 1
      ext z
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨(p,j),rfl,hb p j⟩
      · rintro ⟨⟨i,j⟩,hi,rfl⟩
        change i=p at hi
        subst i
        exact ⟨j,(hb p j).symm⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [hp, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      change g (standardBlock9 p j) ∈ coordinateSpan b _
      rw [hx, coordinateSpan, Basis.mem_span_image]
      intro q hq
      by_contra hh
      change ¬q.1 = p at hh
      have hcoord := hcoords p j q
      rw [ite_eq_right hh] at hcoord
      exact (Finsupp.mem_support_iff.mp hq) hcoord
    · have h₁ : LinearIndependent K (g ∘ standardBlock9 p) := by
        have hh : g ∘ standardBlock9 p = e ∘ (b ∘ fun j : Fin 3 => (p,j)) := funext (hx p)
        rw [hh]
        exact (b.linearIndependent.comp _ (fun _ _ h => congrArg Prod.snd h)).map'
          e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
      have h₂ : LinearIndependent K (v (firstBlock9 p)) := by
        have he : v (firstBlock9 p) = b ∘ fun j : Fin 3 => (p,j) := funext fun j => (hb p j).symm
        rw [he]
        exact b.linearIndependent.comp _ (fun _ _ h => congrArg Prod.snd h)
      change finrank K (Submodule.span K (Set.range (g ∘ standardBlock9 p))) =
        finrank K (Submodule.span K (Set.range (v (firstBlock9 p))))
      rw [finrank_span_eq_card h₁, finrank_span_eq_card h₂]

end

end Trivector
