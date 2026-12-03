module

public import BDdGLeanFormalization.PureConeArchivedData
public import BDdGLeanFormalization.PureConeHyperplane
public import BDdGLeanFormalization.PureConeCertificate
public import BDdGLeanFormalization.PureConeHistorical44
public import BDdGLeanFormalization.PureConeHistorical45
public import BDdGLeanFormalization.Rank.Lifting

/-! # Concrete archived auxiliary rank inputs -/

open Module Set Set.powersetCard exteriorPower
open BDD.GeneralDegree
open scoped Classical

namespace PureCone.Archived

@[expose] public section

def openStates : List (ℕ × ℕ) :=
  ([6,7,8,9,10,11,12,13,14,15,16,17,18,20,24,26,28,32,34,36,40].map
    (fun h => (4,h))) ++ [(5,5),(6,3)]

abbrev OpenConeKey := {k : ℕ × ℕ // k ∈ openStates}

theorem witnessStates_eq : witnessStates = [(4,3),(4,4),(4,5)] ++ openStates := rfl

theorem openStates_length : openStates.length = 23 := rfl

private theorem openStates_minimum (key : OpenConeKey) : 4 ≤ key.val.1 ∧ 3 ≤ key.val.2 := by
  have hh : openStates.all (fun k => decide (4 ≤ k.1 ∧ 3 ≤ k.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hh _ key.property)

def degree (key : OpenConeKey) := key.val.1-3
def height (key : OpenConeKey) := key.val.2
def ambient (key : OpenConeKey) := degree key+3+height key-1
def target (key : OpenConeKey) := projectedBudget key.val.1 key.val.2

def ordinaryData (q h : ℕ) : Array (Array ℕ) :=
  ((packed q h).filter fun x => !x.1).map Prod.snd

def pairedData (q h : ℕ) : Array (Array ℕ) :=
  ((packed q h).filter Prod.fst).map Prod.snd

abbrev ordinaryBlocks (key : OpenConeKey) := ordinaryData key.val.1 key.val.2
abbrev pairedBlocks (key : OpenConeKey) := pairedData key.val.1 key.val.2

def validFrame (s n : ℕ) (words : Array ℕ) : Bool :=
  (words.size == s) && ((List.range s).all fun i =>
    (words[i]! < 2^n) && ((List.range s).all fun j => words[i]!.testBit j == (i == j)))

def validData (q h : ℕ) : Bool :=
  let ordinary := ordinaryData q h
  let paired := pairedData q h
  (ordinary.size == outsideCount q h) && (paired.size == pairCount q h) &&
    (ordinary.toList.all (validFrame (q-2) (q+h-1))) &&
    (paired.toList.all (validFrame (q-1) (q+h-1)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem archive_valid (key : OpenConeKey) : validData key.val.1 key.val.2 = true := by
  have h : openStates.all (fun k => validData k.1 k.2) = true := by decide +kernel
  exact List.all_eq_true.mp h _ key.property

/-- A bit from a stored frame, interpreted as a signed integer coefficient. -/
def bitEntry (word column : ℕ) : ℤ := if word.testBit column then 1 else 0

def frame (s n : ℕ) (data : Array ℕ) (i : Fin s) (t : Fin n) : ℤ :=
  bitEntry data[i.val]! t.val

/-- The common first rows, then either one of the two final rows. -/
def side {a : ℕ} {V : Type*} (v : Fin (a+2) → V) (second : Bool) : Fin (a+1) → V :=
  Fin.snoc (fun i => v i.castSucc.castSucc)
    (v (if second then Fin.last (a+1) else (Fin.last a).castSucc))

def coordinate {n : ℕ} (j : ℕ) (t : Fin n) : ℤ := if t.val = j then 1 else 0

abbrev Columns (key : OpenConeKey) :=
  (Fin (ordinaryBlocks key).size × Fin (height key+1)) ⊕
    (Fin (pairedBlocks key).size × (Unit ⊕ (Bool × Fin (height key))))

/-- Ordinary blocks are grouped first. Within a pair the shared column comes
first, followed by the complementary directions for each of its two sides. -/
def columnFrame (key : OpenConeKey) (c : Columns key) : Fin (degree key+2) → Fin (ambient key) → ℤ :=
  match c with
  | .inl (i,j) => Fin.snoc (frame (degree key+1) (ambient key) (ordinaryBlocks key)[i])
      (coordinate (degree key+1+j.val))
  | .inr (i,.inl _) => frame (degree key+2) (ambient key) (pairedBlocks key)[i]
  | .inr (i,.inr (second,j)) =>
      Fin.snoc (side (frame (degree key+2) (ambient key) (pairedBlocks key)[i]) second)
        (coordinate (degree key+2+j.val))

/-- The signed determinant matrix of the archived chart generators. -/
noncomputable def integerAuxMatrix (key : OpenConeKey) :
    Matrix (powersetCard (Fin (ambient key)) (degree key+2)) (Columns key) ℤ :=
  fun s c => (Matrix.of fun i j => columnFrame key c i (ofFinEmbEquiv.symm s j)).det

noncomputable def auxMatrix (key : OpenConeKey) :=
  (integerAuxMatrix key).map (Int.castRingHom (ZMod 2))

/-- In the binary verifier, appending one row uses addition of unsigned minors. -/
theorem det_binary_append_row {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) (ZMod 2)) :
    A.det = ∑ j : Fin (d+1), A (Fin.last d) j *
      (A.submatrix Fin.castSucc j.succAbove).det := by
  classical
  rw [Matrix.det_succ_row A (Fin.last d)]
  have h : (-1 : ZMod 2) = 1 := by decide
  simp only [h, one_pow, one_mul, Fin.succAbove_last]


def FiniteMatrixRanks : Prop := ∀ key : OpenConeKey, target key ≤ (auxMatrix key).rank


variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem bitFrame_chart {s n : ℕ} (hs : s ≤ n) (words : Array ℕ)
    (h : validFrame s n words = true) :
    LinearIndependent K (fun i : Fin s => fun t : Fin n => (frame s n words i t : K)) := by
  let p : (Fin n → K) →ₗ[K] (Fin s → K) :=
    LinearMap.pi fun t => LinearMap.proj (Fin.castLE hs t)
  have hp : p ∘ (fun i : Fin s => fun t : Fin n => (frame s n words i t : K)) =
      Pi.basisFun K (Fin s) := by
    funext i j
    have hi := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i.val
      (List.mem_range.mpr i.isLt)
    have hj := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hi).2 j.val
      (List.mem_range.mpr j.isLt)
    have hbit := beq_iff_eq.mp hj
    change (bitEntry words[i.val]! j.val : K) = Pi.basisFun K (Fin s) i j
    rw [bitEntry, hbit, Pi.basisFun_apply]
    by_cases hij : j = i
    · subst j
      simp
    · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e.symm)
      simp [hne, Pi.single_eq_of_ne hij]
  exact LinearIndependent.of_comp p (hp.symm ▸ (Pi.basisFun K (Fin s)).linearIndependent)

omit [CharZero K] in
theorem snoc_mem {V : Type*} [AddCommGroup V] [Module K V] {s : ℕ}
    (v : Fin s → V) (x : V) :
    ιMulti K (s+1) (Fin.snoc v x) ∈ wedgePiece (Submodule.span K (range v)) s := by
  let f : Fin (s+1) → V := Fin.snoc v 0
  have hf : Submodule.span K (range f) = Submodule.span K (range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine Fin.lastCases ?_ (fun t => ?_) i
      · rw [show f (Fin.last s) = 0 from Fin.snoc_last ..]
        exact Submodule.zero_mem _
      · rw [show f t.castSucc = v t from Fin.snoc_castSucc ..]
        exact Submodule.subset_span (mem_range_self _)
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.castSucc, Fin.snoc_castSucc ..⟩
  rw [← hf, wedgePiece_eq_span_replacements]
  apply Submodule.subset_span
  refine ⟨(Fin.last s,x),congrArg (ιMulti K (s+1)) ?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [f]
  · simp [f, Fin.castSucc_ne_last]

private theorem side_false {a : ℕ} {V : Type*} (v : Fin (a+2) → V) :
    side v false = v ∘ Fin.castSucc := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [side]
  · simp [side]

omit [CharZero K] in
private theorem pair_properties {a n : ℕ} {v : Fin (a+2) → (Fin n → K)}
    (hv : LinearIndependent K v) (hn : a+2 < n) :
    let X := Submodule.span K (range (side v false))
    let Y := Submodule.span K (range (side v true))
    (finrank K X = a+1 ∧ finrank K Y = a+1 ∧ finrank K ↥(X ⊓ Y) = a) ∧
    finrank K ↥(wedgePiece X (a+1) ⊔ wedgePiece Y (a+1)) = 2*(n-(a+1))-1 := by
  obtain ⟨u,hu⟩ := exists_linearIndependent_snoc_of_lt_finrank hv (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hn)
  let f : Fin (a+3) → (Fin n → K) := Fin.snoc v u
  have he (second : Bool) : f ∘ standardPairRows a second = side v second := by
    let core := Fin.init (Fin.init v)
    let x := Fin.init v (Fin.last a)
    let y := v (Fin.last (a+1))
    have hinit : (Fin.snoc core x : Fin (a+1) → (Fin n → K)) = Fin.init v :=
      Fin.snoc_init_self _
    have hv' : (Fin.snoc (Fin.snoc core x) y : Fin (a+2) → (Fin n → K)) = v := by
      rw [hinit, Fin.snoc_init_self]
    have hh := standardPairRows_snoc core x y u second
    rw [hv'] at hh
    refine hh.trans ?_
    unfold side
    congr 1
    cases second <;> rfl
  have hz (s : Bool) : auxPlane (K := K) f s = Submodule.span K (range (side v s)) :=
    congrArg (fun w => Submodule.span K (range w)) (he s)
  dsimp only
  rw [← hz false, ← hz true]
  refine ⟨⟨auxPlane_dim f hu false, auxPlane_dim f hu true, auxPlane_inf_dim f hu⟩,?_⟩
  have hn' : a+3 ≤ finrank K (Fin n → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hh := auxPiece_dim f hu true hn'
  change finrank K ↥(wedgePiece (auxPlane f false) (a+1) ⊔ wedgePiece (auxPlane f true) (a+1)) =
    2*(finrank K (Fin n → K)-(a+1))-1 at hh
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
  exact hh

omit [CharZero K] in
private theorem col_cast_det (key : OpenConeKey) (c : Columns key) :
    ((integerAuxMatrix key).map (Int.castRingHom K)).col c =
      ((Pi.basisFun K (Fin (ambient key))).exteriorPower (degree key+2)).equivFun
        (ιMulti K (degree key+2) fun i t => (columnFrame key c i t : K)) := by
  funext s
  change ((integerAuxMatrix key s c : ℤ) : K) =
    ((Pi.basisFun K (Fin (ambient key))).exteriorPower (degree key+2)).repr _ s
  rw [repr_ιMulti_eq_det]
  let M : Matrix (Fin (degree key+2)) (Fin (degree key+2)) ℤ :=
    Matrix.of fun i j => columnFrame key c i (ofFinEmbEquiv.symm s j)
  change (Int.castRingHom K) M.det = _
  rw [RingHom.map_det]
  congr 1

omit [CharZero K] in
private theorem castColumn_snoc {s n : ℕ} (v : Fin s → Fin n → ℤ) (x : Fin n → ℤ) :
    (fun (i : Fin (s+1)) (t : Fin n) => ((Fin.snoc v x : Fin (s+1) → Fin n → ℤ) i t : K)) =
      Fin.snoc (fun i t => (v i t : K)) (fun t => (x t : K)) := by
  funext i t
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

omit [CharZero K] in
private theorem castColumn_side {a n : ℕ} (v : Fin (a+2) → Fin n → ℤ) (s : Bool) :
    (fun (i : Fin (a+1)) (t : Fin n) => (side v s i t : K)) =
      side (fun i t => (v i t : K)) s := by
  unfold side
  rw [castColumn_snoc]

theorem column_count (key : OpenConeKey) : Fintype.card (Columns key) = target key := by
  have hv := archive_valid key
  simp only [validData, Bool.and_eq_true, beq_iff_eq] at hv
  simp only [Columns, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_bool, hv.1.1.1, hv.1.1.2]
  unfold target projectedBudget height
  ring

theorem row_count (key : OpenConeKey) :
    Fintype.card (powersetCard (Fin (ambient key)) (degree key+2)) =
      rightDim key.val.1 key.val.2 := by
  have hq := (openStates_minimum key).1
  have h1 : degree key+3 = key.val.1 := by unfold degree; omega
  have h2 : degree key+2 = key.val.1-1 := by omega
  rw [← Module.finrank_eq_card_basis ((Pi.basisFun ℚ (Fin (ambient key))).exteriorPower
    (degree key+2)), exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, h2]
  simp [ambient, h1, height, rightDim]

set_option maxHeartbeats 2000000 in
/-- An actual archived finite-field matrix supplies its characteristic-zero
auxiliary configuration. -/
theorem auxiliary_of_matrix_rank (key : OpenConeKey) (hr : target key ≤ (auxMatrix key).rank) :
    AuxiliaryIndependent K key.val.1 key.val.2 := by
  have hd := openStates_minimum key
  obtain ⟨⟨q,h0⟩,hk⟩ := key
  change 4 ≤ q ∧ 3 ≤ h0 at hd
  obtain ⟨a0,rfl⟩ : ∃ a0, q = a0+3 := ⟨q-3, by omega⟩
  let key : OpenConeKey := ⟨(a0+3,h0),hk⟩
  change target key ≤ (auxMatrix key).rank at hr
  change AuxiliaryIndependent K key.val.1 key.val.2
  let a := degree key
  let h := height key
  let n := ambient key
  have hq : a+3 = key.val.1 := rfl
  have hs : a+1 = key.val.1-2 := by omega
  have ht : a+2 = key.val.1-1 := by omega
  have hn : n = key.val.1+key.val.2-1 := rfl
  have hn' : a+2 < n := by change a0+2 < a0+3+h0-1; omega
  have hv := archive_valid key
  simp only [validData, Bool.and_eq_true, beq_iff_eq] at hv
  let eA := finCongr hv.1.1.1.symm
  let eP := finCongr hv.1.1.2.symm
  let vA (i : Fin (ordinaryBlocks key).size) (j : Fin (a+1)) (t : Fin n) : K :=
    frame (a+1) n (ordinaryBlocks key)[i] j t
  let vP (i : Fin (pairedBlocks key).size) (j : Fin (a+2)) (t : Fin n) : K :=
    frame (a+2) n (pairedBlocks key)[i] j t
  have hA (i : Fin (ordinaryBlocks key).size) : LinearIndependent K (vA i) :=
    bitFrame_chart (by omega) _ (by
      rw [hs, hn]
      exact List.all_eq_true.mp hv.1.2 _ (by simp))
  have hP (i : Fin (pairedBlocks key).size) : LinearIndependent K (vP i) :=
    bitFrame_chart (by omega) _ (by
      rw [ht, hn]
      exact List.all_eq_true.mp hv.2 _ (by simp))
  let A (i : Fin _) := Submodule.span K (range (vA (eA i)))
  let X (i : Fin _) := Submodule.span K (range (side (vP (eP i)) false))
  let Y (i : Fin _) := Submodule.span K (range (side (vP (eP i)) true))
  have hAd (i : Fin (outsideCount key.val.1 key.val.2)) : finrank K (A i) = a+1 :=
    (finrank_span_eq_card (hA (eA i))).trans (Fintype.card_fin _)
  have hPd (i : Fin (pairCount key.val.1 key.val.2)) :=
    pair_properties (hP (eP i)) hn'
  let S := (⨆ i, wedgePiece (A i) (a+1)) ⊔
    ⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1)
  let E := ((Pi.basisFun K (Fin n)).exteriorPower (a+2)).equivFun
  have hM : Submodule.span K (range ((integerAuxMatrix key).map (Int.castRingHom K)).col) ≤
      S.map E.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    rw [col_cast_det]
    apply Submodule.mem_map_of_mem
    have ha (i : Fin (ordinaryBlocks key).size) :
        wedgePiece (Submodule.span K (range (vA i))) (a+1) ≤ S := by
      have hi := le_iSup (fun j => wedgePiece (A j) (a+1)) (eA.symm i)
      exact (by simpa only [A, eA.apply_symm_apply] using hi :
        wedgePiece (Submodule.span K (range (vA i))) (a+1) ≤
          ⨆ j, wedgePiece (A j) (a+1)).trans le_sup_left
    have hpair (i : Fin (pairedBlocks key).size) :
        wedgePiece (Submodule.span K (range (side (vP i) false))) (a+1) ⊔
        wedgePiece (Submodule.span K (range (side (vP i) true))) (a+1) ≤ S := by
      have hi := le_iSup (fun j => wedgePiece (X j) (a+1) ⊔ wedgePiece (Y j) (a+1)) (eP.symm i)
      have he : (wedgePiece (Submodule.span K (range (side (vP i) false))) (a+1) ⊔
          wedgePiece (Submodule.span K (range (side (vP i) true))) (a+1)) ≤
          ⨆ j, wedgePiece (X j) (a+1) ⊔ wedgePiece (Y j) (a+1) := by
        simpa only [X, Y, eP.apply_symm_apply] using hi
      exact he.trans le_sup_right
    rcases c with ⟨i,j⟩ | ⟨i,u|⟨second,j⟩⟩
    · dsimp only [columnFrame]
      rw [castColumn_snoc]
      exact ha i (snoc_mem (vA i) _)
    · have hm := snoc_mem (K := K) (side (vP i) false) (vP i (Fin.last (a+1)))
      have hi : side (vP i) false = Fin.init (vP i) := side_false _
      have hw : ιMulti K (a+2) (vP i) ∈
          wedgePiece (Submodule.span K (range (side (vP i) false))) (a+1) := by
        rw [hi, Fin.snoc_init_self] at hm
        rw [hi]
        exact hm
      exact hpair i (Submodule.mem_sup_left hw)
    · dsimp only [columnFrame]
      rw [castColumn_snoc, castColumn_side]
      cases second
      · exact hpair i (Submodule.mem_sup_left (snoc_mem (K := K) (side (vP i) false) _))
      · exact hpair i (Submodule.mem_sup_right (snoc_mem (K := K) (side (vP i) true) _))
  have hmod := RankCertificate.rank_zmod_le_charZero (L := K) (integerAuxMatrix key) 2
  have hr' := hr.trans hmod
  rw [Matrix.rank_eq_finrank_span_cols] at hr'
  have hlo : target key ≤ finrank K S :=
    hr'.trans ((Submodule.finrank_mono hM).trans_eq (E.finrank_map_eq S))
  have hnh : n-(a+1) = h+1 := by dsimp [h,height]; rw [hn]; omega
  have hhi : finrank K S ≤ target key := by
    refine (finrank_sup_bound _ _).trans ?_
    have ha := finrank_iSup_fin_le (fun i => wedgePiece (A i) (a+1)) (d := h+1)
      (fun i => ((finrank_cone _ (hAd i)).trans (by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        exact hnh)).le)
    have hp := finrank_iSup_fin_le (fun i => wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1))
      (d := 2*h+1) (fun i => by
        change finrank K ↥(wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1)) ≤ _
        have hp := (hPd i).2
        rw [hnh] at hp
        exact hp.le.trans (by omega))
    exact (Nat.add_le_add ha hp).trans_eq (by unfold target projectedBudget; dsimp [h,height]; omega)
  unfold AuxiliaryIndependent
  rw [← hn]
  refine ⟨A,X,Y,fun i => (hAd i).trans hs, ?_,?_⟩
  · exact fun i => ⟨(hPd i).1.1.trans hs, (hPd i).1.2.1.trans hs, (hPd i).1.2.2.trans
      (by omega)⟩
  · have he (U : Submodule K (Fin n → K)) :
        cone (key.val.1-1) U = wedgePiece U (a+1) := by
      exact degreeFiltration_succ U (a+1)
    have heq : ((⨆ i, cone (key.val.1-1) (A i)) ⊔
        (⨆ i, cone (key.val.1-1) (X i) ⊔ cone (key.val.1-1) (Y i))) = S :=
      congrArg₂ (· ⊔ ·) (iSup_congr fun i => he (A i))
        (iSup_congr fun i => congrArg₂ (· ⊔ ·) (he (X i)) (he (Y i)))
    exact (congrArg (fun T : Submodule K (⋀[K]^(a+2) (Fin n → K)) => finrank K T) heq).trans
      (le_antisymm hhi hlo)

theorem interpolates_of_matrix_ranks (h : FiniteMatrixRanks) :
    ∀ q h, 4 ≤ q → Interpolates K q h := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply interpolates_of_finite_auxiliary
  intro q height hmem
  rw [witnessStates_eq, List.mem_append] at hmem
  rcases hmem with hclosed | hopen
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hclosed
    rcases hclosed with he | he | he
    · cases he
      exact auxiliary43
    · cases he
      exact Cone44.auxiliary44 K
    · cases he
      exact auxiliary45
  · exact auxiliary_of_matrix_rank ⟨(q,height),hopen⟩ (h ⟨(q,height),hopen⟩)

end
end PureCone.Archived
