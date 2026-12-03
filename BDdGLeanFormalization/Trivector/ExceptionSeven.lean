module

public import BDdGLeanFormalization.Trivector.ExceptionGeometry

/-! # The elementary normal form for three planes in seven dimensions -/

open Module exteriorPower Set PolynomialRank MvPolynomial

namespace Trivector

@[expose] public section

variable {K : Type*} [Field K]

abbrev Blocks7 := (Fin 2 × Fin 3) ⊕ Unit

def firstBlock7 (i : Fin 2) : Fin 3 := i.castSucc

def unitFinOne : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩

def blockLabel7 : Blocks7 ≃ Fin 7 :=
  (Equiv.sumCongr finProdFinEquiv unitFinOne).trans
    finSumFinEquiv

def standardBlock7 (i : Fin 2) (j : Fin 3) : Fin 7 → K :=
  Pi.single (blockLabel7 (.inl (i,j))) 1

def extra7 : Fin 7 → K := Pi.single (blockLabel7 (.inr ())) 1

def standard7 : Fin 3 → Frame K (Fin 7) :=
  Fin.lastCases (Fin.snoc (fun j : Fin 2 => standardBlock7 0 j.castSucc +
    standardBlock7 1 j.castSucc) extra7) standardBlock7

@[simp] theorem standard7_first (i : Fin 2) : standard7 (K := K) (firstBlock7 i) = standardBlock7 i :=
  Fin.lastCases_castSucc i

@[simp] theorem standard7_last : standard7 (K := K) 2 =
    Fin.snoc (fun j : Fin 2 => standardBlock7 0 j.castSucc + standardBlock7 1 j.castSucc) extra7 :=
  Fin.lastCases_last

/-- The seven selected rows consist of the first two planes and the last row
of the third, giving an affine choice of the extra direction. -/
def selectBasis7 : Blocks7 → Fin 3 × Fin 3
  | .inl (p,i) => (firstBlock7 p,i)
  | .inr _ => (2,2)

def selectPair7 (i : Fin 2) : Fin 3 ⊕ Fin 3 → Fin 3 × Fin 3
  | .inl j => (firstBlock7 i,j)
  | .inr j => (2,j)

/-- A finite subfamily of rows that has one independent evaluation has
independent rows on a nonempty polynomial open locus. -/
theorem generic_selected_rows {n r : ℕ} {J : Type*} [Fintype J]
    (select : J → Fin r × Fin 3) (v : Fin r → Frame K (Fin n))
    (hv : LinearIndependent K (fun p => v (select p).1 (select p).2)) :
    Generic (fun x : Fin r × Fin 3 × Fin n → K =>
      LinearIndependent K (fun p => patternFrame fullPattern x (select p).1 (select p).2)) := by
  let A : Matrix (Fin n) J (MvPolynomial (Fin r × Fin 3 × Fin n) K) :=
    Matrix.of fun j p => X ((select p).1,(select p).2,j)
  have hc (x : Fin r × Fin 3 × Fin n → K) : (A.map (eval x)).col =
      fun p => patternFrame fullPattern x (select p).1 (select p).2 := by
    funext p j
    exact eval_X _
  refine (generic_independent_columns A ⟨fun p => v p.1 p.2.1 p.2.2, ?_⟩).mono
    fun x hx => (hc x) ▸ hx
  rw [hc]
  exact hv

private theorem standardBasis7_independent :
    LinearIndependent K (fun p => standard7 (K := K) (selectBasis7 p).1 (selectBasis7 p).2) := by
  have h (p : Blocks7) : standard7 (selectBasis7 p).1 (selectBasis7 p).2 =
      (Pi.basisFun K (Fin 7)) (blockLabel7 p) := by
    cases p with
    | inl p =>
      rcases p with ⟨i,j⟩
      simp [selectBasis7, standardBlock7, Pi.basisFun_apply]
    | inr p =>
      cases p
      change standard7 (K := K) 2 2 = _
      rw [standard7_last, show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
      simp [extra7, Pi.basisFun_apply]
  exact (funext h).symm ▸ (Pi.basisFun K (Fin 7)).linearIndependent.comp _ blockLabel7.injective

/-- The normal-form open conditions, stated on ordered frame rows. -/
def Open7 (v : Fin 3 → Frame K (Fin 7)) : Prop :=
  LinearIndependent K (fun p => v (selectBasis7 p).1 (selectBasis7 p).2) ∧
  ∀ i : Fin 2, LinearIndependent K (fun p => v (selectPair7 i p).1 (selectPair7 i p).2)

/-- Read the six independent coefficients of a standard pair. -/
private def decodePair7 (i : Fin 2) : (Fin 7 → K) →ₗ[K] (Fin 3 ⊕ Fin 3 → K) :=
  let j : Fin 2 := if i=0 then 1 else 0
  let coord (p : Blocks7) : (Fin 7 → K) →ₗ[K] K := LinearMap.proj (blockLabel7 p)
  LinearMap.pi (Sum.elim
    (fun k : Fin 3 => coord (.inl (i,k)) -
      if k.val < 2 then coord (.inl (j,k)) else 0)
    (fun k : Fin 3 => if k.val < 2 then coord (.inl (j,k)) else coord (.inr ())))

private theorem standardPair7_independent (i : Fin 2) :
    LinearIndependent K (fun p => standard7 (K := K) (selectPair7 i p).1 (selectPair7 i p).2) := by
  apply LinearIndependent.of_comp (decodePair7 i)
  have he : (decodePair7 i) ∘ (fun p => standard7 (K := K) (selectPair7 i p).1 (selectPair7 i p).2) =
      Pi.basisFun K (Fin 3 ⊕ Fin 3) := by
    have h₀ (u : Fin 2 → Fin 7 → K) (z : Fin 7 → K) :
        Fin.snoc (α := fun _ => Fin 7 → K) u z (0 : Fin 3) = u 0 := Fin.snoc_castSucc _ _ (0 : Fin 2)
    have h₁ (u : Fin 2 → Fin 7 → K) (z : Fin 7 → K) :
        Fin.snoc (α := fun _ => Fin 7 → K) u z (1 : Fin 3) = u 1 := Fin.snoc_castSucc _ _ (1 : Fin 2)
    have h₂ (u : Fin 2 → Fin 7 → K) (z : Fin 7 → K) :
        Fin.snoc (α := fun _ => Fin 7 → K) u z (2 : Fin 3) = z := Fin.snoc_last _ _
    funext p q
    fin_cases i <;> rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
      simp only [Function.comp_apply, selectPair7, standard7_first, standard7_last] <;>
      norm_num [decodePair7, standardBlock7, extra7, blockLabel7, unitFinOne,
        finProdFinEquiv, finSumFinEquiv, Pi.basisFun_apply, Pi.single_apply, Fin.castSucc, Fin.natAdd,
        h₀, h₁, h₂, Fin.ext_iff]

  rw [he]
  exact (Pi.basisFun K _).linearIndependent

theorem generic_normal7_conditions :
    Generic (fun x : Fin 3 × Fin 3 × Fin 7 → K => Open7 (patternFrame fullPattern x)) :=
  (generic_selected_rows selectBasis7 standard7 standardBasis7_independent).and
    (Generic.forall_fintype _ fun i => generic_selected_rows (selectPair7 i) standard7
      (standardPair7_independent i))

/-- Keep one of the first two blocks, and the extra coordinate. -/
noncomputable def project7 (b : Basis Blocks7 K (Fin 7 → K)) (i : Fin 2) :
    (Fin 7 → K) →ₗ[K] (Fin 3 → K) × K :=
  (LinearMap.pi fun j => b.coord (.inl (i,j))).prod (b.coord (.inr ()))

private theorem project7_ker (b : Basis Blocks7 K (Fin 7 → K)) (i j : Fin 2) (hij : i ≠ j) :
    (project7 b i).ker = coordinateSpan b (Set.range fun l : Fin 3 => Sum.inl (j,l)) := by
  ext v
  rw [LinearMap.mem_ker, coordinateSpan, Basis.mem_span_image]
  constructor
  · intro h p hp
    cases p with
    | inr u =>
      cases u
      have hz : b.repr v (Sum.inr ()) = 0 := congrArg Prod.snd h
      exact ((Finsupp.mem_support_iff.mp hp) hz).elim
    | inl p =>
      rcases p with ⟨k,l⟩
      by_cases hk : k=i
      · subst k
        have hz : b.repr v (Sum.inl (i,l)) = 0 := congrFun (congrArg Prod.fst h) l
        exact ((Finsupp.mem_support_iff.mp hp) hz).elim
      · have hk' : k=j := by
          have h₁ := k.isLt
          have h₂ := j.isLt
          have h₃ := i.isLt
          have h₄ : k.val ≠ i.val := fun he => hk (Fin.ext he)
          have h₅ : i.val ≠ j.val := fun he => hij (Fin.ext he)
          apply Fin.ext
          omega
        exact ⟨l, by rw [hk']⟩
  · intro h
    apply Prod.ext
    · funext l
      change b.repr v (Sum.inl (i,l)) = 0
      by_contra h0
      obtain ⟨k,hk⟩ := h (Finsupp.mem_support_iff.mpr h0)
      exact hij (congrArg Prod.fst (Sum.inl.inj hk).symm)
    · change b.repr v (Sum.inr ()) = 0
      by_contra h0
      obtain ⟨k,hk⟩ := h (Finsupp.mem_support_iff.mpr h0)
      cases hk

private theorem project7_basis (b : Basis Blocks7 K (Fin 7 → K)) (i : Fin 2) :
    project7 b i (b (.inr ())) = (0,1) := by
  apply Prod.ext
  · funext j
    change b.repr (b (Sum.inr ())) (Sum.inl (i,j)) = 0
    simp
  · change b.repr (b (Sum.inr ())) (Sum.inr ()) = 1
    simp

/-- The concatenated six independent rows ensure injectivity after quotienting
by the opposite three-plane. -/
theorem independent_project7 (v : Fin 3 → Frame K (Fin 7)) (h : Open7 v)
    (b : Basis Blocks7 K (Fin 7 → K))
    (hb : ∀ i j, b (.inl (i,j)) = v (firstBlock7 i) j) (i j : Fin 2) (hij : i ≠ j) :
    LinearIndependent K (project7 b i ∘ v 2) := by
  let g := fun p => v (selectPair7 j p).1 (selectPair7 j p).2
  have hdis : Disjoint (Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3))
      (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_,rfl⟩ ⟨_,he⟩
    cases he
  have hd := (h.2 j).disjoint_span_image hdis
  have hu : g '' Set.range Sum.inr = Set.range (v 2) := by
    rw [← Set.range_comp]
    rfl
  have ht : g '' Set.range Sum.inl = b '' Set.range (fun l : Fin 3 => Sum.inl (j,l)) := by
    rw [← Set.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext fun l => (hb j l).symm)
  change Disjoint (Submodule.span K (g '' Set.range Sum.inr))
    (Submodule.span K (g '' Set.range Sum.inl)) at hd
  rw [hu,ht] at hd
  apply ((project7 b i).linearIndependent_iff_of_disjoint ?_).mpr
  · exact (h.2 j).comp Sum.inr Sum.inr_injective
  · rw [project7_ker b i j hij]
    exact hd

/-- Remove the extra coordinate from the first two vectors of the third frame. -/
def planarPart7 (u : Fin 3 → (Fin 7 → K)) (coeffs : Fin 3 → K) (j : Fin 2) :
    Fin 7 → K :=
  u j.castSucc - coeffs j.castSucc • u 2

private theorem independent_planar_projection7 (u : Frame K (Fin 7))
    (π : (Fin 7 → K) →ₗ[K] (Fin 3 → K) × K)
    (hu : LinearIndependent K (π ∘ u)) (he : π (u 2) = (0,1)) :
    LinearIndependent K (fun j => (π (planarPart7 u (fun l => (π (u l)).2) j)).1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let z : Fin 3 → K := Fin.snoc c (-(∑ k : Fin 2, c k * (π (u k.castSucc)).2))
  have hh : ∑ k, z k • (π ∘ u) k = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [z, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
    rw [show Fin.last 2 = (2 : Fin 3) from rfl, he]
    apply Prod.ext
    · have hx : ∑ k : Fin 2, c k • (π (u k.castSucc)).1 = 0 := by
        have hy (k : Fin 2) : (π (planarPart7 u (fun l => (π (u l)).2) k)).1 =
            (π (u k.castSucc)).1 := by
          rw [planarPart7, map_sub, map_smul, he]
          simp
        simp_rw [hy] at hc
        exact hc
      simpa using hx
    · simp
  simpa [z] using Fintype.linearIndependent_iff.mp hu z hh j.castSucc

/-- An independent pair in the three-dimensional block extends to a basis,
while retaining the first two positions. -/
theorem exists_extend_pair7 (v : Fin 2 → (Fin 3 → K)) (hv : LinearIndependent K v) :
    ∃ b : Basis (Fin 3) K (Fin 3 → K), ∀ j : Fin 2, b j.castSucc = v j := by
  have hn : Submodule.span K (Set.range v) ≠ ⊤ := by
    intro he
    have hh := finrank_span_eq_card hv
    rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hh
    omega
  obtain ⟨x,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  let b := basisOfLinearIndependentOfCardEqFinrank (hv.finSnoc hx.2) (by simp)
  exact ⟨b, fun j => by simp [b]⟩

private noncomputable def changeBlocks7 (d : Fin 2 → Basis (Fin 3) K (Fin 3 → K)) :
    (Blocks7 → K) ≃ₗ[K] (Blocks7 → K) where
  toFun x := Sum.elim (fun p => (d p.1).equivFun.symm (fun j => x (.inl (p.1,j))) p.2)
    (fun u => x (.inr u))
  invFun x := Sum.elim (fun p => (d p.1).equivFun (fun j => x (.inl (p.1,j))) p.2)
    (fun u => x (.inr u))
  left_inv x := by
    funext p
    rcases p with ⟨i,j⟩ | u
    · change (d i).equivFun ((d i).equivFun.symm (fun l => x (.inl (i,l)))) j = _
      rw [LinearEquiv.apply_symm_apply]
    · rfl
  right_inv x := by
    funext p
    rcases p with ⟨i,j⟩ | u
    · change (d i).equivFun.symm ((d i).equivFun (fun l => x (.inl (i,l)))) j = _
      rw [LinearEquiv.symm_apply_apply]
    · rfl
  map_add' x y := by
    funext p
    rcases p with ⟨i,j⟩ | u
    · exact congrFun (map_add (d i).equivFun.symm (fun l => x (.inl (i,l))) (fun l => y (.inl (i,l)))) j
    · rfl
  map_smul' k x := by
    funext p
    rcases p with ⟨i,j⟩ | u
    · exact congrFun (map_smul (d i).equivFun.symm k (fun l => x (.inl (i,l)))) j
    · rfl

private theorem equivFun_single7 (b : Basis Blocks7 K (Fin 7 → K)) (p : Blocks7) :
    b.equivFun (b p) = Pi.single p 1 := by
  rw [← Basis.equivFun_symm_single, LinearEquiv.apply_symm_apply]

/-- The seven-dimensional open locus admits the elementary two-block normal form. -/
theorem normal_form7 (v : Fin 3 → Frame K (Fin 7)) (h : Open7 v) :
    ∃ g : (Fin 7 → K) ≃ₗ[K] (Fin 7 → K), ∀ i,
      (Submodule.span K (Set.range (standard7 i))).map g.toLinearMap =
        Submodule.span K (Set.range (v i)) := by
  let b := basisOfLinearIndependentOfCardEqFinrank h.1 (by simp)
  have hb (i : Fin 2) (j : Fin 3) : b (.inl (i,j)) = v (firstBlock7 i) j := by
    simp [b, selectBasis7]
  have hbE : b (.inr ()) = v 2 2 := by simp [b, selectBasis7]
  let coeffs : Fin 3 → K := fun j => b.coord (.inr ()) (v 2 j)
  let w := planarPart7 (v 2) coeffs
  have hwtop (j : Fin 2) : b.coord (.inr ()) (w j) = 0 := by
    rw [show w j = v 2 j.castSucc - coeffs j.castSucc • v 2 2 from rfl,
      map_sub, map_smul, ← hbE]
    change b.repr _ _ - b.repr _ _ * b.repr (b (Sum.inr ())) (Sum.inr ()) = 0
    simp
  have hi (i : Fin 2) : LinearIndependent K (fun j => (project7 b i (w j)).1) := by
    have hd : i ≠ (if i=0 then 1 else 0) := by fin_cases i <;> decide
    have hp := independent_project7 v h b hb i _ hd
    have he : project7 b i (v 2 2) = (0,1) := hbE ▸ project7_basis b i
    exact independent_planar_projection7 _ _ hp he
  choose d hd using fun i => exists_extend_pair7 _ (hi i)
  let b₀ := (Pi.basisFun K (Fin 7)).reindex blockLabel7.symm
  let E := b.equivFun.trans ((changeBlocks7 d).trans b.equivFun.symm)
  let g := b₀.equivFun.trans ((changeBlocks7 d).trans b.equivFun.symm)
  have hstd (i : Fin 2) (j : Fin 3) : b₀ (.inl (i,j)) = standardBlock7 i j := by
    simp [b₀, standardBlock7, Basis.reindex_apply, Pi.basisFun_apply]
  have hstdE : b₀ (.inr ()) = (extra7 : Fin 7 → K) := by
    simp [b₀, extra7, Basis.reindex_apply, Pi.basisFun_apply]
  have hg (p : Blocks7) : g (b₀ p) = E (b p) := by
    change b.equivFun.symm (changeBlocks7 d (b₀.equivFun (b₀ p))) =
      b.equivFun.symm (changeBlocks7 d (b.equivFun (b p)))
    rw [equivFun_single7, equivFun_single7]
  have hgb (i : Fin 2) (j : Fin 3) : g (standardBlock7 i j) = E (b (.inl (i,j))) :=
    hstd i j ▸ hg (.inl (i,j))
  have hcoords (i : Fin 2) (j : Fin 3) (p : Fin 2 × Fin 3) :
      b.equivFun (E (b (.inl (i,j)))) (.inl p) =
        if p.1 = i then (d i j) p.2 else 0 := by
    change b.equivFun (b.equivFun.symm (changeBlocks7 d (b.equivFun (b (.inl (i,j)))))) (.inl p) = _
    rw [LinearEquiv.apply_symm_apply, equivFun_single7]
    change (d p.1).equivFun.symm
      (fun l => Pi.single (M := fun _ : Blocks7 => K) (.inl (i,j)) 1 (.inl (p.1,l))) p.2 = _
    by_cases hp : p.1=i
    · have hs : (fun l => Pi.single (M := fun _ : Blocks7 => K) (.inl (i,j)) 1
          (.inl (p.1,l))) = Pi.single (M := fun _ : Fin 3 => K) j 1 := by
        funext l
        simp [Pi.single_apply, Prod.mk.injEq, hp]
      rw [ite_eq_left hp, hs, congrArg d hp, Basis.equivFun_symm_single]
    · have hs : (fun l => Pi.single (M := fun _ : Blocks7 => K) (.inl (i,j)) 1
          (.inl (p.1,l))) = 0 := by
        funext l
        simp [Prod.mk.injEq, Ne.symm hp]
      rw [ite_eq_right hp, hs, map_zero]
      rfl
  have htop (i : Fin 2) (j : Fin 3) :
      b.equivFun (E (b (.inl (i,j)))) (.inr ()) = 0 := by
    change b.equivFun (b.equivFun.symm (changeBlocks7 d (b.equivFun (b (.inl (i,j)))))) (.inr ()) = _
    rw [LinearEquiv.apply_symm_apply, equivFun_single7]
    change (Pi.single (M := fun _ : Blocks7 => K) (.inl (i,j)) 1) (.inr ()) = _
    simp
  have hE : E (b (.inr ())) = b (.inr ()) := by
    apply b.equivFun.injective
    change b.equivFun (b.equivFun.symm (changeBlocks7 d (b.equivFun (b (.inr ()))))) =
      b.equivFun (b (.inr ()))
    rw [LinearEquiv.apply_symm_apply, equivFun_single7]
    funext p
    cases p with
    | inr p => rfl
    | inl p =>
      change (d p.1).equivFun.symm
          (fun l => Pi.single (M := fun _ : Blocks7 => K) (.inr ()) 1 (.inl (p.1,l))) p.2 =
          (Pi.single (M := fun _ : Blocks7 => K) (.inr ()) 1) (.inl p)
      have hs : (fun l => Pi.single (M := fun _ : Blocks7 => K) (.inr ()) 1 (.inl (p.1,l))) = 0 := by
        funext l
        simp
      rw [hs, map_zero]
      simp
  have hge : g extra7 = v 2 2 := by rw [← hstdE, hg, hE, hbE]
  have hgw (j : Fin 2) :
      g (standardBlock7 0 j.castSucc + standardBlock7 1 j.castSucc) = w j := by
    rw [map_add, hgb, hgb]
    apply b.equivFun.injective
    rw [map_add]
    funext p
    cases p with
    | inr p =>
      cases p
      change b.equivFun (E (b (.inl (0,j.castSucc)))) (.inr ()) +
        b.equivFun (E (b (.inl (1,j.castSucc)))) (.inr ()) = b.coord (.inr ()) (w j)
      rw [htop, htop, hwtop, add_zero]
    | inl p =>
      change b.equivFun (E (b (.inl (0,j.castSucc)))) (.inl p) +
        b.equivFun (E (b (.inl (1,j.castSucc)))) (.inl p) = b.equivFun (w j) (.inl p)
      rw [hcoords, hcoords, hd, hd]
      rcases p with ⟨i,l⟩
      fin_cases i <;> simp [project7, Basis.equivFun_apply, Basis.coord_apply]
  refine ⟨g, ?_⟩
  intro i
  refine Fin.lastCases (motive := fun i => (Submodule.span K (Set.range (standard7 i))).map
    g.toLinearMap = Submodule.span K (Set.range (v i))) ?_ (fun p => ?_) i
  · rw [show Fin.last 2 = (2 : Fin 3) from rfl, standard7_last,
      Submodule.map_span, ← Set.range_comp]
    let W := Submodule.span K (Set.range (Fin.snoc (α := fun _ => Fin 7 → K) w (v 2 2)))
    have hspan : (g.toLinearMap : (Fin 7 → K) → (Fin 7 → K)) ∘ Fin.snoc
        (fun j : Fin 2 => standardBlock7 0 j.castSucc + standardBlock7 1 j.castSucc) extra7 =
        Fin.snoc (α := fun _ => Fin 7 → K) w (v 2 2) := by
      funext j
      refine Fin.lastCases (motive := fun j => _ = Fin.snoc (α := fun _ => Fin 7 → K) w (v 2 2) j) ?_ (fun l => ?_) j
      · rw [Function.comp_apply, Fin.snoc_last, Fin.snoc_last]
        change g extra7 = v 2 2
        exact hge
      · rw [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]
        change g (standardBlock7 0 l.castSucc + standardBlock7 1 l.castSucc) = w l
        exact hgw l
    rw [hspan]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      refine Fin.lastCases (motive := fun j => Fin.snoc (α := fun _ => Fin 7 → K) w (v 2 2) j ∈ _) ?_ (fun l => ?_) j
      · rw [Fin.snoc_last]
        exact Submodule.subset_span (Set.mem_range_self _)
      · rw [Fin.snoc_castSucc]
        exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self _))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      refine Fin.lastCases (motive := fun j => v 2 j ∈ W) ?_ (fun l => ?_) j
      · apply Submodule.subset_span
        exact ⟨Fin.last 2,Fin.snoc_last _ _⟩
      · have hm : w l + coeffs l.castSucc • v 2 2 ∈ W :=
          Submodule.add_mem W (Submodule.subset_span ⟨l.castSucc,Fin.snoc_castSucc _ _ _⟩)
            (Submodule.smul_mem W _ (Submodule.subset_span ⟨Fin.last 2,Fin.snoc_last _ _⟩))
        simpa only [w, planarPart7, sub_add_cancel] using hm
  · rw [show p.castSucc = firstBlock7 p from rfl, standard7_first, Submodule.map_span, ← Set.range_comp]
    have hspan : Submodule.span K (Set.range (v (firstBlock7 p))) =
        coordinateSpan b (Set.range fun j : Fin 3 => Sum.inl (p,j)) := by
      rw [coordinateSpan, ← Set.range_comp]
      exact congrArg (fun f => Submodule.span K (Set.range f)) (funext fun j => (hb p j).symm)
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [hspan, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      change g (standardBlock7 p j) ∈ coordinateSpan b _
      rw [hgb, coordinateSpan, Basis.mem_span_image]
      intro q hq
      rcases q with ⟨i,l⟩ | u
      · by_cases hi : i=p
        · exact ⟨l,by rw [hi]⟩
        · have he := hcoords p j (i,l)
          rw [ite_eq_right hi] at he
          exact ((Finsupp.mem_support_iff.mp hq) he).elim
      · cases u
        exact ((Finsupp.mem_support_iff.mp hq) (htop p j)).elim
    · have hi' : Function.Injective (fun j : Fin 3 => (Sum.inl (p,j) : Blocks7)) :=
        fun _ _ he => congrArg Prod.snd (Sum.inl.inj he)
      have h1 : LinearIndependent K (g ∘ standardBlock7 p) := by
        have hh : g ∘ standardBlock7 p = E ∘ (b ∘ fun j : Fin 3 => (Sum.inl (p,j) : Blocks7)) :=
          funext (hgb p)
        rw [hh]
        exact (b.linearIndependent.comp _ hi').map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
      have h2 : LinearIndependent K (v (firstBlock7 p)) := by
        have he : v (firstBlock7 p) = b ∘ fun j : Fin 3 => (Sum.inl (p,j) : Blocks7) :=
          funext fun j => (hb p j).symm
        rw [he]
        exact b.linearIndependent.comp _ hi'
      change finrank K (Submodule.span K (Set.range (g ∘ standardBlock7 p))) =
        finrank K (Submodule.span K (Set.range (v (firstBlock7 p))))
      rw [finrank_span_eq_card h1, finrank_span_eq_card h2]

end

end Trivector
