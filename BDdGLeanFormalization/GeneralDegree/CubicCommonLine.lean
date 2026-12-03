module

public import BDdGLeanFormalization.GeneralDegree.CubicPrefix
public import BDdGLeanFormalization.GeneralDegree.CommonLineRight
public import BDdGLeanFormalization.GeneralDegree.CofactorPeeling
import Mathlib.Algebra.CharZero.Infinite

/-! # The common-line cubic specialization in the Gr(4,253) record -/

open Module Set exteriorPower PolynomialRank MvPolynomial
open PolynomialRank.Families (Slot)
open BDD.GeneralDegree.CubicPiece (count)
open scoped Classical

namespace BDD.GeneralDegree

@[expose] public section

namespace CommonLine

/-- Slots for the ordinary tangents, common-line supports, ordinary cones,
inside cofactors and transverse cofactors, in that order. -/
abbrev Index (a s c b x : ℕ) := Fin a ⊕ Fin s ⊕ Fin c ⊕ Fin b ⊕ Fin x

def tag {a s c b x : ℕ} : Index a s c b x → PeelBlock
  | .inl _ => .tangent
  | .inr (.inl _) => .commonLineTangent
  | .inr (.inr (.inl _)) => .cone
  | .inr (.inr (.inr (.inl _))) => .insideCofactor
  | .inr (.inr (.inr (.inr _))) => .outsideCofactor

abbrev Frames (H : Type*) (a s c b x : ℕ) := (i : Index a s c b x) → Fin ((tag i).length 2) → H

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
variable {a s c b x : ℕ}

noncomputable def plane (v : Frames H a s c b x) :=
  peelFrameSpan (K := K) 2 tag v

noncomputable def left (v : Frames H a s c b x) :=
  ⨆ i, (tag i).left 2 (plane (K := K) v i)

noncomputable def right (v : Frames H a s c b x) :=
  ⨆ i, (tag i).right 2 (plane (K := K) v i)

noncomputable def parent (v : Frames H a s c b x) :=
  ⨆ i, (tag i).parent 2 (plane (K := K) v i)

private theorem iSup_split {E : Type*} [CompleteLattice E] {u v : ℕ} (f : Fin (u+v) → E) :
    (⨆ i, f i) = (⨆ i : Fin u, f (i.castAdd v)) ⊔ (⨆ i : Fin v, f (i.natAdd u)) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    exact Fin.addCases
      (fun j => (le_iSup (fun j : Fin u => f (j.castAdd v)) j).trans le_sup_left)
      (fun j => (le_iSup (fun j : Fin v => f (j.natAdd u)) j).trans le_sup_right) i
  · exact sup_le (iSup_le fun i => le_iSup f (i.castAdd v))
      (iSup_le fun i => le_iSup f (i.natAdd u))

private theorem iSup_kind {E : Type*} [CompleteLattice E] (f : CubicPiece → E) :
    (⨆ i, f i) = f .tangent ⊔ f .cone ⊔ f .cofactor := by
  refine le_antisymm (iSup_le ?_) (sup_le (sup_le (le_iSup f _) (le_iSup f _)) (le_iSup f _))
  intro i
  cases i
  · exact le_sup_left.trans le_sup_left
  · exact le_sup_right.trans le_sup_left
  · exact le_sup_right

private theorem span_of_submodule_finrank [FiniteDimensional K H] {U : Submodule K H} {d : ℕ}
    (hU : finrank K U = d) :
    ∃ v : Fin d → H, Submodule.span K (Set.range v) = U := by
  let f := (finBasis K U).reindex (finCongr hU)
  refine ⟨U.subtype ∘ f, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, f.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Radial extension realizes the full left trace, including the radial
wedges of the very frames which will contribute squares on the right. -/
theorem left_witness [FiniteDimensional K H] {L : ℕ}
    (h : ∃ v : (t : Slot (count a (s+c) b)) → Fin t.1.size → H,
      finrank K ↥(⨆ t : Slot (count a (s+c) b),
        t.1.space (Submodule.span K (range (v t)))) = L)
    (hcap : L+x ≤ finrank K (⋀[K]^3 H)) :
    ∃ v : Frames H a s c b x, finrank K (left (K := K) v) = L+x := by
  obtain ⟨v,hv⟩ := h
  let S := ⨆ t : Slot (count a (s+c) b), t.1.space (Submodule.span K (range (v t)))
  have hS : finrank K S = L := hv
  obtain ⟨R,hR,hr⟩ := exists_radial_extension (r := x) S (by rwa [hS])
  choose u hu using fun i => span_of_submodule_finrank (hR i)
  let f : Frames H a s c b x := fun i => match i with
    | .inl j => v ⟨.tangent,j⟩
    | .inr (.inl j) => v ⟨.cone,j.castAdd c⟩
    | .inr (.inr (.inl j)) => v ⟨.cone,j.natAdd s⟩
    | .inr (.inr (.inr (.inl j))) => v ⟨.cofactor,j⟩
    | .inr (.inr (.inr (.inr j))) => u j
  have hf : left (K := K) f = S ⊔ ⨆ i, powerPiece (R i) 3 := by
    unfold left plane peelFrameSpan S
    rw [iSup_sigma, iSup_kind]
    let T (i : Fin a) := wedgePiece (Submodule.span K (range (v ⟨.tangent,i⟩))) 2
    let C (i : Fin (s+c)) := wedgePiece (Submodule.span K (range (v ⟨.cone,i⟩))) 2
    let B (i : Fin b) := powerPiece (Submodule.span K (range (v ⟨.cofactor,i⟩))) 3
    simp only [iSup_sum]
    change (⨆ i, T i) ⊔ ((⨆ i : Fin s, C (i.castAdd c)) ⊔
      ((⨆ i : Fin c, C (i.natAdd s)) ⊔ ((⨆ i, B i) ⊔
        ⨆ i : Fin x, powerPiece (Submodule.span K (range (u i))) 3))) =
      ((⨆ i, T i) ⊔ (⨆ i, C i) ⊔ (⨆ i, B i)) ⊔ ⨆ i, powerPiece (R i) 3
    rw [iSup_split C]
    simp only [hu]
    ac_rfl
  rw [hS] at hr
  exact ⟨f, hf ▸ hr⟩

/-- Lift the independently established right square witness to the same slots,
partitioning its list of three-planes into tangents and transverse cofactors. -/
theorem right_witness [FiniteDimensional K H] {r : ℕ}
    (X : Fin s → Submodule K H) (hX : ∀ i, finrank K (X i) = 2)
    (W : Fin c → Submodule K H) (hW : ∀ i, finrank K (W i) = 2)
    (A : List (ExteriorSquare.Plane K H)) (hA : A.length = a+x)
    (hr : finrank K ↥((⨆ i, wedgePiece (X i) 1) ⊔
      (ExteriorSquare.spanPlanes A ⊔ ⨆ i, powerPiece (W i) 2)) = r) :
    ∃ v : Frames H a s c b x, finrank K (right (K := K) v) = r := by
  let P (i : Fin (a+x)) := A.get (Fin.cast hA.symm i)
  choose y hy using fun i => span_of_submodule_finrank (P i).property
  choose u hu using fun i => span_of_submodule_finrank (hX i)
  choose w hw using fun i => span_of_submodule_finrank (hW i)
  let f : Frames H a s c b x := fun i => match i with
    | .inl j => y (j.castAdd x)
    | .inr (.inl j) => u j
    | .inr (.inr (.inl j)) => w j
    | .inr (.inr (.inr (.inl _))) => fun _ => 0
    | .inr (.inr (.inr (.inr j))) => y (j.natAdd a)
  have hf : right (K := K) f = (⨆ i, wedgePiece (X i) 1) ⊔
      (ExteriorSquare.spanPlanes A ⊔ ⨆ i, powerPiece (W i) 2) := by
    unfold right plane peelFrameSpan
    have hA' : ExteriorSquare.spanPlanes A = ⨆ i : Fin (a+x), powerPiece (P i).val 2 := by
      rw [ExteriorSquare.spanPlanes_eq_iSup,
        ← (Fin.castOrderIso hA.symm).surjective.iSup_comp]
      rfl
    rw [hA', iSup_split (fun i : Fin (a+x) => powerPiece (P i).val 2)]
    simp only [iSup_sum]
    change (⨆ i : Fin a, powerPiece (Submodule.span K (range (y (i.castAdd x)))) 2) ⊔
      ((⨆ i, wedgePiece (Submodule.span K (range (u i))) 1) ⊔
        ((⨆ i, powerPiece (Submodule.span K (range (w i))) 2) ⊔
          ((⨆ _ : Fin b, (⊥ : Submodule K (⋀[K]^2 H))) ⊔
            ⨆ j : Fin x, powerPiece (Submodule.span K (range (y (j.natAdd a)))) 2))) = _
    simp only [hy, hu, hw, iSup_bot, bot_sup_eq]
    generalize (⨆ i : Fin a, powerPiece (P (i.castAdd x)).val 2) = TA
    generalize (⨆ i : Fin x, powerPiece (P (i.natAdd a)).val 2) = TZ
    generalize (⨆ i, wedgePiece (X i) 1) = SX
    generalize (⨆ i, powerPiece (W i) 2) = SW
    ac_rfl
  exact ⟨f, hf ▸ hr⟩

set_option maxHeartbeats 1500000 in
/-- The supports can be made independent on the same coordinate space as both
rank loci. This condition concerns all the support rows together. -/
theorem generic_support_rows {n : ℕ} (hs : 2*s ≤ n) :
    Generic (fun z : (Σ i : Index a s c b x, Fin ((tag i).length 2) × Fin n) → K =>
      LinearIndependent K (fun j : Fin s × Fin 2 => fun k : Fin n =>
        z ⟨.inr (.inl j.1),j.2,k⟩)) := by
  let e : (Fin s × Fin 2) ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))
  let A : Matrix (Fin n) (Fin s × Fin 2)
      (MvPolynomial (Σ i : Index a s c b x, Fin ((tag i).length 2) × Fin n) K) :=
    Matrix.of fun k j => X ⟨.inr (.inl j.1),j.2,k⟩
  let z : (Σ i : Index a s c b x, Fin ((tag i).length 2) × Fin n) → K :=
    fun ⟨i,j,k⟩ => match i with
      | .inr (.inl p) => (Pi.basisFun K (Fin n)) (e (p,j)) k
      | _ => 0
  have hEval (y : (Σ i : Index a s c b x, Fin ((tag i).length 2) × Fin n) → K) :
      (A.map (eval y)).col = fun (j : Fin s × Fin 2) (k : Fin n) => y ⟨.inr (.inl j.1),j.2,k⟩ :=
    funext fun _ => funext fun _ => eval_X _
  apply (Trivector.generic_independent_columns A ⟨z,?_⟩).mono
  · intro y hy
    rwa [hEval] at hy
  · rw [hEval]
    exact (Pi.basisFun K (Fin n)).linearIndependent.comp e e.injective

/-- Left and right witnesses in this literal specialization combine with the
directness of the common-line supports. The same frames give both child bounds. -/
theorem simultaneous {n l r : ℕ} [Infinite K] (hn : 4 ≤ n) (hs : 2*s ≤ n)
    (hL : ∃ f : Frames (Fin n → K) a s c b x, l ≤ finrank K (left (K := K) f))
    (hR : ∃ f : Frames (Fin n → K) a s c b x, r ≤ finrank K (right (K := K) f)) :
    ∃ f : Frames (Fin n → K) a s c b x, (∀ i, LinearIndependent K (f i)) ∧
      LinearIndependent K (fun j : Fin s × Fin 2 => f (.inr (.inl j.1)) j.2) ∧
      l ≤ finrank K (left (K := K) f) ∧ r ≤ finrank K (right (K := K) f) ∧
      l+r ≤ finrank K (parent (K := K) f) := by
  let bas := Pi.basisFun K (Fin n)
  have available (i : Index a s c b x) : (tag i).length 2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    rcases i with i|i|i|i|i <;>
      first | exact hn | exact (by omega : 3 ≤ n) | exact (by omega : 2 ≤ n)
  have h := generic_cofactor_peeling_of_child_ranks bas 1 tag available hL hR
  obtain ⟨z,⟨hf,hzl,hzr⟩,hz⟩ := (h.and
    (generic_support_rows (K := K) (a := a) (c := c) (b := b) (x := x) hs)).exists
  let f : Frames (Fin n → K) a s c b x := fun i => frameAt bas (fun t => z ⟨i,t⟩)
  have hsup : LinearIndependent K (fun j : Fin s × Fin 2 => f (.inr (.inl j.1)) j.2) := by
    simpa [f, frameAt, bas, Pi.basisFun_equivFun] using hz
  refine ⟨f,hf,hsup,hzl,hzr,?_⟩
  unfold parent
  rw [cofactor_peeling_rank 2 (by decide)]
  exact Nat.add_le_add hzl hzr

private theorem budget_sup {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A B : Submodule K V} {a b : ℕ} (ha : finrank K A ≤ a) (hb : finrank K B ≤ b) :
    finrank K ↥(A ⊔ B) ≤ a+b := by
  have hr := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

private theorem budget_frames {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {r d : ℕ} (A : Fin r → Submodule K V) (h : ∀ i, finrank K (A i) ≤ d) :
    finrank K ↥(⨆ i, A i) ≤ r*d := by
  have hu := finrank_sup_iSup_le (⊥ : Submodule K V) A
  rw [bot_sup_eq, finrank_bot, zero_add] at hu
  refine hu.trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  simp

/-- A full tuple for this node has the nominal upper bound, including the
smaller right budget forced by the shared support. -/
theorem archived_253_rank_upper (f : Frames (Fin 250 → K) 2628 15 1 151503 5401)
    (hf : ∀ i, LinearIndependent K (f i))
    (hs : LinearIndependent K (fun j : Fin 15 × Fin 2 => f (.inr (.inl j.1)) j.2)) :
    finrank K (parent (K := K) f) ≤ 2596480 := by
  have hdim : ∀ i, finrank K (plane (K := K) f i) = (tag i).length 2 := fun i =>
    (finrank_span_eq_card (hf i)).trans (Fintype.card_fin _)
  have h250 := ExteriorSquare.finrank_coord K 250
  let T (i : Fin 2628) := plane (K := K) f (.inl i)
  let X (i : Fin 15) := plane (K := K) f (.inr (.inl i))
  let W (i : Fin 1) := plane (K := K) f (.inr (.inr (.inl i)))
  let C (i : Fin 151503) := plane (K := K) f (.inr (.inr (.inr (.inl i))))
  let Z (i : Fin 5401) := plane (K := K) f (.inr (.inr (.inr (.inr i))))
  have hX : finrank K ↥(⨆ i, X i) = 30 := by
    have he : Submodule.span K (range (fun j : Fin 15 × Fin 2 =>
        f (.inr (.inl j.1)) j.2)) = ⨆ i, X i := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun i => Submodule.span_le.mpr ?_)
      · rintro _ ⟨⟨i,j⟩,rfl⟩
        exact Submodule.mem_iSup_of_mem i (Submodule.subset_span (mem_range_self j))
      · rintro _ ⟨j,rfl⟩
        exact Submodule.subset_span (mem_range_self (i,j))
    rw [← he, finrank_span_eq_card hs]
    simp
  have hXR : finrank K ↥(⨆ i, wedgePiece (X i) 1) = 7035 := by
    rw [iSup_square_wedge, finrank_wedgePiece, hX, h250]
    decide
  have hLE : left (K := K) f = (⨆ i, wedgePiece (T i) 2) ⊔
      ((⨆ i, wedgePiece (X i) 2) ⊔ ((⨆ i, wedgePiece (W i) 2) ⊔
      ((⨆ i, powerPiece (C i) 3) ⊔ (⨆ i, powerPiece (Z i) 3)))) := by
    unfold left
    simp only [iSup_sum]
    rfl
  have hL : finrank K (left (K := K) f) ≤ 2565357 := by
    rw [hLE]
    have ht := budget_frames (fun i => wedgePiece (T i) 2) (d := 742)
      (fun i => by rw [finrank_tangent _ (k := 2) (hdim (.inl i)), h250])
    have hx := budget_frames (fun i => wedgePiece (X i) 2) (d := 248)
      (fun i => by rw [finrank_cone _ (k := 2) (hdim (.inr (.inl i))), h250])
    have hw := budget_frames (fun i => wedgePiece (W i) 2) (d := 248)
      (fun i => by rw [finrank_cone _ (k := 2) (hdim (.inr (.inr (.inl i)))), h250])
    have hc := budget_frames (fun i => powerPiece (C i) 3) (d := 4)
      (fun i => (finrank_cofactor _ (q := 3) (hdim (.inr (.inr (.inr (.inl i)))))).le)
    have hz := budget_frames (fun i => powerPiece (Z i) 3) (d := 1)
      (fun i => (finrank_radial _ (q := 3) (hdim (.inr (.inr (.inr (.inr i)))))).le)
    exact budget_sup ht (budget_sup hx (budget_sup hw (budget_sup hc hz)))
  have hRE : right (K := K) f = (⨆ i, powerPiece (T i) 2) ⊔
      ((⨆ i, wedgePiece (X i) 1) ⊔ ((⨆ i, powerPiece (W i) 2) ⊔
      (⨆ i, powerPiece (Z i) 2))) := by
    unfold right
    simp only [iSup_sum]
    change (⨆ i, powerPiece (T i) 2) ⊔
      ((⨆ i, wedgePiece (X i) 1) ⊔ ((⨆ i, powerPiece (W i) 2) ⊔
      ((⨆ _ : Fin 151503, (⊥ : Submodule K (⋀[K]^2 (Fin 250 → K)))) ⊔
        (⨆ i, powerPiece (Z i) 2)))) = _
    rw [iSup_bot, bot_sup_eq]
  have hR : finrank K (right (K := K) f) ≤ 31123 := by
    rw [hRE]
    have ht := budget_frames (fun i => powerPiece (T i) 2) (d := 3)
      (fun i => (finrank_cofactor _ (q := 2) (hdim (.inl i))).le)
    have hw := budget_frames (fun i => powerPiece (W i) 2) (d := 1)
      (fun i => (finrank_radial _ (q := 2) (hdim (.inr (.inr (.inl i))))).le)
    have hz := budget_frames (fun i => powerPiece (Z i) 2) (d := 3)
      (fun i => (finrank_cofactor _ (q := 2) (hdim (.inr (.inr (.inr (.inr i)))))).le)
    exact budget_sup ht (budget_sup hXR.le (budget_sup hw hz))
  unfold parent
  rw [cofactor_peeling_rank 2 (by decide)]
  exact Nat.add_le_add hL hR

end CommonLine

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- The actual common-line cubic node of the Gr(4,253) specialization. The
fifteen supports share one transverse line and are independent in the hyperplane. -/
theorem archived_253_common_line_from_cubic_finite {K : Type*} [Field K] [CharZero K]
    (h : CubicFiniteInputs K) :
    ∃ f : CommonLine.Frames (Fin 250 → K) 2628 15 1 151503 5401,
      (∀ i, LinearIndependent K (f i)) ∧
      LinearIndependent K (fun j : Fin 15 × Fin 2 => f (.inr (.inl j.1)) j.2) ∧
      2565357 ≤ finrank K (CommonLine.left (K := K) f) ∧
      31123 ≤ finrank K (CommonLine.right (K := K) f) ∧
      finrank K (CommonLine.parent (K := K) f) = 2596480 := by
  have hcap : 2559956+5401 ≤ finrank K (⋀[K]^3 (Fin 250 → K)) := by
    rw [exteriorPower.finrank_eq, ExteriorSquare.finrank_coord]
    decide
  obtain ⟨v,_,hv⟩ := archived_253_left_from_cubic_finite h
  have hl := CommonLine.left_witness (a := 2628) (s := 15) (c := 1) (b := 151503)
    ⟨v,hv⟩ hcap
  obtain ⟨X,A,R,hX,_,hA,hR,hr⟩ := archived_253_right_exists K
  have hr' : finrank K ↥((⨆ i, wedgePiece (X i) 1) ⊔
      (ExteriorSquare.spanPlanes A ⊔ ⨆ _ : Fin 1, powerPiece R 2)) = 31123 := by
    have hW : (⨆ _ : Fin 1, powerPiece R 2) = powerPiece R 2 := iSup_unique _
    rwa [hW]
  have hr'' := CommonLine.right_witness (a := 2628) (x := 5401) (b := 151503)
    X hX (fun _ : Fin 1 => R) (fun _ => hR) A hA hr'
  obtain ⟨f,hf,hs,hl,hr,hp⟩ := CommonLine.simultaneous
    (n := 250) (l := 2565357) (r := 31123) (a := 2628) (s := 15) (c := 1) (b := 151503) (x := 5401)
    (by decide) (by decide)
    (by obtain ⟨f,hf⟩ := hl; exact ⟨f,hf.ge⟩)
    (by obtain ⟨f,hf⟩ := hr''; exact ⟨f,hf.ge⟩)
  exact ⟨f,hf,hs,hl,hr,(CommonLine.archived_253_rank_upper f hf hs).antisymm hp⟩


end
end BDD.GeneralDegree
