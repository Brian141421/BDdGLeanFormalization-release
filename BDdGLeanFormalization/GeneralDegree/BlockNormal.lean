module

public import BDdGLeanFormalization.GeneralDegree.Duality

/-! # A common normal form for complementary blocks and one diagonal -/

open Module exteriorPower Set PolynomialRank MvPolynomial

namespace BDD.GeneralDegree

set_option maxHeartbeats 1200000

@[expose] public section

variable {K : Type*} [Field K] {s degree : ℕ}

abbrev BlockLabel (s degree : ℕ) := Fin s × Fin (degree+1)

def blockIndex : BlockLabel s degree ≃ Fin (s*(degree+1)) := finProdFinEquiv

def coordinatePlaneIndex (i : Fin s) : Fin (s+1) := i.castSucc

/-- A standard frame in one of the three coordinate blocks. -/
def coordinateFrame (i : Fin s) (j : Fin (degree+1)) : Fin (s*(degree+1)) → K :=
  Pi.single (blockIndex (i,j)) 1

/-- Coordinate planes followed by their common diagonal plane. -/
noncomputable def diagonalFrame : Fin (s+1) → Frame K (Fin (s*(degree+1))) degree :=
  Fin.lastCases (fun j => ∑ i : Fin s, coordinateFrame i j) coordinateFrame

@[simp] theorem diagonalFrame_first (i : Fin s) : diagonalFrame (K := K) (degree := degree) (coordinatePlaneIndex i) = coordinateFrame i :=
  Fin.lastCases_castSucc i

@[simp] theorem diagonalFrame_last : diagonalFrame (K := K) (degree := degree) (Fin.last s) = fun j => ∑ i : Fin s, coordinateFrame i j :=
  Fin.lastCases_last

/-- Replace the indicated coordinate plane by the final plane before testing row independence. -/
def selectedRows (q : Option (Fin s)) (v : Fin (s+1) → Frame K (Fin (s*(degree+1))) degree) (p : BlockLabel s degree) : Fin (s*(degree+1)) → K :=
  v (if some p.1 = q then Fin.last s else coordinatePlaneIndex p.1) p.2

private theorem selectedRows_independent (q : Option (Fin s)) :
    LinearIndependent K (selectedRows q (diagonalFrame (K := K) (degree := degree))) := by
  let a := blockIndex (s := s) (degree := degree)
  have hsingle (p : BlockLabel s degree) (i : Fin s) (j : Fin (degree+1)) :
      coordinateFrame (K := K) p.1 p.2 (a (i,j)) = if p.1=i ∧ p.2=j then 1 else 0 := by
    change (Pi.single (M := fun _ : Fin (s*(degree+1)) => K) (a p) 1) (a (i,j)) = _
    have he : a (i,j) = a p ↔ p.1=i ∧ p.2=j := by
      constructor
      · intro h
        have h' := (a.injective h).symm
        exact ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩
      · intro h
        exact congrArg a (Prod.ext h.1 h.2).symm
    simp only [Pi.single_apply, he]
  have hcoord (p : BlockLabel s degree) (i : Fin s) (j : Fin (degree+1)) :
      selectedRows q diagonalFrame p (a (i,j)) =
        if p.2 = j ∧ (some p.1 = q ∨ p.1 = i) then 1 else (0 : K) := by
    unfold selectedRows
    by_cases h : some p.1 = q
    · rw [ite_eq_left h, diagonalFrame_last]
      change (∑ l : Fin s, coordinateFrame (K := K) l p.2) (a (i,j)) = _
      rw [Finset.sum_apply]
      change (∑ l : Fin s, coordinateFrame (K := K) (l,p.2).1 (l,p.2).2 (a (i,j))) = _
      simp only [h, true_or, and_true]
      have hs (l : Fin s) : coordinateFrame (K := K) l p.2 (a (i,j)) =
          (if l=i ∧ p.2=j then 1 else 0) := hsingle (l,p.2) i j
      simp_rw [hs]
      by_cases hj : p.2=j <;> simp [hj]
    · rw [ite_eq_right h, diagonalFrame_first, hsingle]
      simp only [h, false_or, and_comm]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  have he (i : Fin s) (j : Fin (degree+1)) :
      (∑ k : BlockLabel s degree, c k * (if k.2=j ∧ (some k.1=q ∨ k.1=i) then 1 else 0)) = 0 := by
    have h := congrFun hc (a (i,j))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hcoord] using h
  have hx (i : Fin s) (j : Fin (degree+1)) : (∑ l : Fin s, if some l=q ∨ l=i then c (l,j) else 0) = 0 := by
    have h := he i j
    rw [Fintype.sum_prod_type] at h
    simp only [mul_ite, mul_one, mul_zero] at h
    have h' (l : Fin s) :
        (∑ k : Fin (degree+1), if k=j ∧ (some l=q ∨ l=i) then c (l,k) else 0) =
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
      have he' (l : Fin s) : (if some l=some d ∨ l=i then c (l,j) else 0) =
          if l=i then c (l,j) else 0 := by
        by_cases h' : l=i
        · simp [h']
        · by_cases hd : l=d <;> simp [h', hd, hzero]
      simpa only [he', Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hx'

theorem generic_block_conditions :
    Generic (fun x : Fin (s+1) × Fin (degree+1) × Fin (s*(degree+1)) → K =>
      ∀ q : Option (Fin s), LinearIndependent K (selectedRows q (fun i j a => x (i,j,a)))) := by
  apply Generic.forall_fintype
  intro q
  exact generic_selected_rows
    (fun i : BlockLabel s degree => (if some i.1=q then Fin.last s else coordinatePlaneIndex i.1, i.2))
    (diagonalFrame (K := K) (degree := degree)) (selectedRows_independent q)

/-- Restriction to one block of the adapted coordinate representation. -/
noncomputable def projectBlock (b : Basis (BlockLabel s degree) K (Fin (s*(degree+1)) → K)) (i : Fin s) :
    (Fin (s*(degree+1)) → K) →ₗ[K] (Fin (degree+1) → K) :=
  LinearMap.pi fun j => b.coord (i,j)

theorem projectBlock_ker (b : Basis (BlockLabel s degree) K (Fin (s*(degree+1)) → K)) (i : Fin s) :
    (projectBlock b i).ker = coordinateSpan b {p | p.1 ≠ i} := by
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

private theorem independent_projected (v : Fin (s+1) → Frame K (Fin (s*(degree+1))) degree)
    (b : Basis (BlockLabel s degree) K (Fin (s*(degree+1)) → K))
    (hb : ∀ i j, b (i,j) = v (coordinatePlaneIndex i) j)
    (h : ∀ i : Fin s, LinearIndependent K (selectedRows (some i) v)) (i : Fin s) :
    LinearIndependent K (projectBlock b i ∘ v (Fin.last s)) := by
  let S : Set (BlockLabel s degree) := {p | p.1=i}
  let T : Set (BlockLabel s degree) := {p | p.1≠i}
  let g := selectedRows (some i) v
  have hdis : Disjoint S T := Set.disjoint_left.mpr fun _ hs ht => ht hs
  have hU : g '' S = Set.range (v (Fin.last s)) := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.2, by simp [g, selectedRows, show p.1=i from hp]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨(i,j),rfl,by simp [g,selectedRows]⟩
  have hT : g '' T = b '' T := by
    apply Set.image_congr
    rintro ⟨p,j⟩ hp
    simp [g, selectedRows, show p≠i from hp, hb]
  have hd := (h i).disjoint_span_image hdis
  change Disjoint (Submodule.span K (g '' S)) (Submodule.span K (g '' T)) at hd
  rw [hU, hT] at hd
  have hin : LinearIndependent K (v (Fin.last s)) := by
    have he : g ∘ (fun j : Fin (degree+1) => (i,j)) = v (Fin.last s) := funext fun j => by simp [g,selectedRows]
    rw [← he]
    exact (h i).comp _ (fun _ _ e => congrArg Prod.snd e)
  apply ((projectBlock b i).linearIndependent_iff_of_disjoint ?_).mpr hin
  rw [projectBlock_ker]
  exact hd

/-- Change coordinates independently within each block. -/
noncomputable def changeBlockLabel (d : Fin s → Basis (Fin (degree+1)) K (Fin (degree+1) → K)) :
    (BlockLabel s degree → K) ≃ₗ[K] (BlockLabel s degree → K) where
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

/-- The open block locus admits the diagonal normal form. -/
theorem block_normal_form [NeZero s] (v : Fin (s+1) → Frame K (Fin (s*(degree+1))) degree)
    (h : ∀ q, LinearIndependent K (selectedRows q v)) :
    ∃ g : (Fin (s*(degree+1)) → K) ≃ₗ[K] (Fin (s*(degree+1)) → K), ∀ i,
      (Submodule.span K (Set.range (diagonalFrame i))).map g.toLinearMap =
        Submodule.span K (Set.range (v i)) := by
  let b := basisOfLinearIndependentOfCardEqFinrank (h none) (by simp)
  have hb (i : Fin s) (j : Fin (degree+1)) : b (i,j) = v (coordinatePlaneIndex i) j := by
    change basisOfLinearIndependentOfCardEqFinrank (h none) _ (i,j) = _
    simp [selectedRows]
  let d (i : Fin s) := basisOfLinearIndependentOfCardEqFinrank
    (independent_projected v b hb (fun i => h (some i)) i) (by simp)
  have hd (i : Fin s) (j : Fin (degree+1)) : d i j = projectBlock b i (v (Fin.last s) j) := by
    change basisOfLinearIndependentOfCardEqFinrank _ _ j = _
    simp [Function.comp_def]
  let b₀ := (Pi.basisFun K (Fin (s*(degree+1)))).reindex blockIndex.symm
  have hb₀ (i : Fin s) (j : Fin (degree+1)) : b₀ (i,j) = coordinateFrame i j := by
    simp [b₀, Basis.reindex_apply, coordinateFrame, Pi.basisFun_apply]
  let e := b.equivFun.trans ((changeBlockLabel d).trans b.equivFun.symm)
  let g := b₀.equivFun.trans ((changeBlockLabel d).trans b.equivFun.symm)
  have hx (i : Fin s) (j : Fin (degree+1)) : g (coordinateFrame i j) = e (b (i,j)) := by
    rw [← hb₀]
    change b.equivFun.symm (changeBlockLabel d (b₀.equivFun (b₀ (i,j)))) =
      b.equivFun.symm (changeBlockLabel d (b.equivFun (b (i,j))))
    have hs (b : Basis (BlockLabel s degree) K (Fin (s*(degree+1)) → K)) :
        b.equivFun (b (i,j)) = Pi.single (i,j) 1 := by
      rw [← Basis.equivFun_symm_single, LinearEquiv.apply_symm_apply]
    rw [hs b₀, hs b]
  have hcoords (i : Fin s) (j : Fin (degree+1)) (p : BlockLabel s degree) :
      b.equivFun (e (b (i,j))) p = if p.1=i then (d i j) p.2 else 0 := by
    change b.equivFun (b.equivFun.symm (changeBlockLabel d (b.equivFun (b (i,j))))) p = _
    rw [LinearEquiv.apply_symm_apply]
    have hs : b.equivFun (b (i,j)) = Pi.single (i,j) 1 := by
      rw [← Basis.equivFun_symm_single, LinearEquiv.apply_symm_apply]
    rw [hs]
    change (d p.1).equivFun.symm (fun l => Pi.single (M := fun _ : BlockLabel s degree => K) (i,j) 1 (p.1,l)) p.2 = _
    by_cases hp : p.1=i
    · have hvec : (fun l => Pi.single (M := fun _ : BlockLabel s degree => K) (i,j) 1 (p.1,l)) = Pi.single j 1 := by
        funext l
        simp [Pi.single_apply, Prod.mk.injEq, hp]
      rw [ite_eq_left hp, hvec, show d p.1 = d i from congrArg d hp, Basis.equivFun_symm_single]
    · have hvec : (fun l => Pi.single (M := fun _ : BlockLabel s degree => K) (i,j) 1 (p.1,l)) = 0 := by
        funext l
        simp [Prod.mk.injEq, Ne.symm hp]
      rw [ite_eq_right hp, hvec, map_zero]
      rfl
  refine ⟨g, ?_⟩
  intro i
  refine Fin.lastCases (motive := fun q => (Submodule.span K (Set.range (diagonalFrame q))).map
    g.toLinearMap = Submodule.span K (Set.range (v q))) ?_ (fun p => ?_) i
  · rw [diagonalFrame_last, Submodule.map_span, ← Set.range_comp]
    congr 1
    apply congrArg Set.range
    funext j
    change g (∑ i : Fin s, coordinateFrame i j) = v (Fin.last s) j
    rw [map_sum]
    apply b.equivFun.injective
    funext p
    simp only [map_sum, Finset.sum_apply, hx, hcoords, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hd]
    rfl
  · rw [show p.castSucc = coordinatePlaneIndex p from rfl, diagonalFrame_first, Submodule.map_span, ← Set.range_comp]
    have hp : Submodule.span K (Set.range (v (coordinatePlaneIndex p))) =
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
      change g (coordinateFrame p j) ∈ coordinateSpan b _
      rw [hx, coordinateSpan, Basis.mem_span_image]
      intro q hq
      by_contra hh
      change ¬q.1 = p at hh
      have hcoord := hcoords p j q
      rw [ite_eq_right hh] at hcoord
      exact (Finsupp.mem_support_iff.mp hq) hcoord
    · have h₁ : LinearIndependent K (g ∘ coordinateFrame p) := by
        have hh : g ∘ coordinateFrame p = e ∘ (b ∘ fun j : Fin (degree+1) => (p,j)) := funext (hx p)
        rw [hh]
        exact (b.linearIndependent.comp _ (fun _ _ h => congrArg Prod.snd h)).map'
          e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
      have h₂ : LinearIndependent K (v (coordinatePlaneIndex p)) := by
        have he : v (coordinatePlaneIndex p) = b ∘ fun j : Fin (degree+1) => (p,j) := funext fun j => (hb p j).symm
        rw [he]
        exact b.linearIndependent.comp _ (fun _ _ h => congrArg Prod.snd h)
      change finrank K (Submodule.span K (Set.range (g ∘ coordinateFrame p))) =
        finrank K (Submodule.span K (Set.range (v (coordinatePlaneIndex p))))
      rw [finrank_span_eq_card h₁, finrank_span_eq_card h₂]

end

end BDD.GeneralDegree
