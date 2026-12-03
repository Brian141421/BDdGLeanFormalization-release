module

public import BDdGLeanFormalization.PureConeSplit
public import BDdGLeanFormalization.ExteriorDuality
public import BDdGLeanFormalization.ExteriorSquareInterpolation

/-! # Pure-cone interpolation and its induction interfaces -/

open Module exteriorPower

namespace PureCone

@[expose] public section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The pure cone of a subspace in exterior degree `q`. -/
noncomputable def cone (q : ℕ) (W : Submodule K V) : Submodule K (⋀[K]^q V) :=
  degreeFiltration W q (q-1)

/-- Attainment of the predicted pure-cone rank at every order in a fixed ambient space. -/
def InterpolatesIn (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (q : ℕ) : Prop :=
  ∀ r : ℕ, ∃ W : Fin r → Submodule K V, (∀ i, finrank K (W i) = q-1) ∧
    finrank K ↥(⨆ i, cone q (W i)) = min (r*(finrank K V-(q-1))) ((finrank K V).choose q)

/-- The two induction parameters encode exterior degree and excess ambient dimension. -/
def Interpolates (K : Type*) [Field K] (q h : ℕ) : Prop :=
  InterpolatesIn K (ExteriorSquare.Coord K (q+h)) q

/-- The projected right subsystem consists of ordinary cones and pairs of
cones on distinct planes intersecting in a hyperplane. -/
def AuxiliaryIndependent (K : Type*) [Field K] (q h : ℕ) : Prop :=
  let H := ExteriorSquare.Coord K (q+h-1)
  ∃ A : Fin (outsideCount q h) → Submodule K H,
    ∃ X Y : Fin (pairCount q h) → Submodule K H,
    (∀ i, finrank K (A i) = q-2) ∧
    (∀ i, finrank K (X i) = q-2 ∧ finrank K (Y i) = q-2 ∧
      finrank K ↥(X i ⊓ Y i) = q-3) ∧
    finrank K ↥((⨆ i, cone (q-1) (A i)) ⊔
      (⨆ i, cone (q-1) (X i) ⊔ cone (q-1) (Y i))) = projectedBudget q h

/-- The lower-degree branch of the coverage theorem supplies the actual
auxiliary rank, since it has no paired blocks. -/
theorem auxiliary_of_lower_degree {q h : ℕ} (hd : LowerDegree q h)
    (ih : Interpolates K (q-1) h) : AuxiliaryIndependent K q h := by
  obtain ⟨hq, hp, hb⟩ := hd
  have hn : q-1+h = q+h-1 := by omega
  unfold Interpolates at ih
  rw [hn] at ih
  obtain ⟨A, hA, hAr⟩ := ih (outsideCount q h)
  have hn' : q-1-1 = q-2 := by omega
  rw [hn', ExteriorSquare.finrank_coord, show q+h-1-(q-2)=h+1 by omega] at hAr
  rw [hn'] at hA
  have hz : IsEmpty (Fin (pairCount q h)) := ⟨fun i => by have := i.isLt; omega⟩
  let X : Fin (pairCount q h) → Submodule K (ExteriorSquare.Coord K (q+h-1)) :=
    fun i => (hz.false i).elim
  refine ⟨A, X, X, hA, fun i => (hz.false i).elim, ?_⟩
  let := hz
  have he : (⨆ i, cone (q-1) (X i) ⊔ cone (q-1) (X i)) = ⊥ :=
    iSup_of_empty _
  rw [he, sup_bot_eq, hAr]
  have hb' : projectedBudget q h = outsideCount q h * (h+1) := by
    simp [projectedBudget, hp]
  rw [hb']
  exact min_eq_left (show outsideCount q h * (h+1) ≤ rightDim q h from hb' ▸ hb)

theorem interpolates_height_zero [FiniteDimensional K V] {q : ℕ} (hq : 0 < q)
    (hV : finrank K V = q) : InterpolatesIn K V q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  intro r
  let b := finBasis K V
  let J : Finset (Fin (finrank K V)) := Finset.univ.erase ⟨0, by omega⟩
  let W := coordinateSpan b (J : Set (Fin (finrank K V)))
  have hW : finrank K W = k := by
    rw [show W = coordinateSpan b (J : Set (Fin (finrank K V))) from rfl,
      finrank_coordinateSpan_finset, show J.card = finrank K V - 1 by simp [J], hV]
    rfl
  refine ⟨fun _ => W, fun _ => hW, ?_⟩
  rw [hV, Nat.choose_self]
  change finrank K ↥(⨆ _ : Fin r, cone (k+1) W) = min (r*(k.succ-k)) 1
  have hc : cone (k+1) W = wedgePiece W k := degreeFiltration_succ W k
  rw [show (⨆ _ : Fin r, cone (k+1) W) = (⨆ _ : Fin r, wedgePiece W k) from
    iSup_congr (fun _ => hc)]
  by_cases hr : r = 0
  · subst r
    rw [iSup_of_empty, finrank_bot, zero_mul, min_eq_left (by omega)]
  · have he : (⨆ _ : Fin r, wedgePiece W k) = wedgePiece W k :=
      le_antisymm (iSup_le fun _ => le_rfl) (le_iSup (fun _ : Fin r => wedgePiece W k)
        ⟨0, Nat.pos_of_ne_zero hr⟩)
    rw [he, finrank_cone W hW, hV]
    have h₁ : k.succ-k = 1 := by omega
    rw [h₁, mul_one, min_eq_right (Nat.pos_of_ne_zero hr)]

private theorem exists_two_plane_span [FiniteDimensional K V]
    (hn : 2 ≤ finrank K V) (r : ℕ) :
    ∃ Z : Fin r → Submodule K V, (∀ i, finrank K (Z i) = 2) ∧
      finrank K ↥(⨆ i, Z i) = min (2*r) (finrank K V) := by
  let n := finrank K V
  change 2 ≤ n at hn
  let b := finBasis K V
  let first : Fin r → ℕ := fun i => min (2*i.val) (n-2)
  let A (i : Fin r) : Fin n := ⟨first i, by have : first i ≤ n-2 := Nat.min_le_right _ _; omega⟩
  let B (i : Fin r) : Fin n := ⟨first i+1, by have : first i ≤ n-2 := Nat.min_le_right _ _; omega⟩
  let T (i : Fin r) : Finset (Fin n) := {A i, B i}
  let Z (i : Fin r) := coordinateSpan b (T i : Set (Fin n))
  have hne (i : Fin r) : A i ≠ B i := by
    intro h
    have h' := congrArg Fin.val h
    change first i = first i + 1 at h'
    omega
  refine ⟨Z, fun i => by rw [finrank_coordinateSpan_finset]; simp [T, hne i], ?_⟩
  let d := min (2*r) n
  let E := Fin.castLEEmb (Nat.min_le_right (2*r) n)
  let J := (Finset.univ : Finset (Fin d)).map E
  have hJ (j : Fin n) : j ∈ J ↔ j.val < d := by
    simp only [J, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => (congrArg Fin.val h) ▸ i.isLt,
      fun h => ⟨⟨j.val,h⟩, Fin.ext rfl⟩⟩
  have hU : (⋃ i : Fin r, (T i : Set (Fin n))) = (J : Set (Fin n)) := by
    ext j
    rw [Set.mem_iUnion, Finset.mem_coe, hJ]
    constructor
    · rintro ⟨i, hi⟩
      have hi' := i.isLt
      have hdn : first i ≤ 2*i.val := Nat.min_le_left _ _
      have hj := j.isLt
      change j ∈ T i at hi
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h
      · have h' : j.val = first i := congrArg Fin.val h
        change j.val < min (2*r) n
        omega
      · have h' : j.val = first i+1 := congrArg Fin.val h
        change j.val < min (2*r) n
        omega
    · intro hj
      have hj' := j.isLt
      have hs : j.val < 2*r := hj.trans_le (Nat.min_le_left _ _)
      let i : Fin r := ⟨j.val/2, by omega⟩
      refine ⟨i, ?_⟩
      have hi : j.val ≤ first i+1 ∧ first i ≤ j.val := by
        change j.val ≤ min (2*(j.val/2)) (n-2)+1 ∧ min (2*(j.val/2)) (n-2) ≤ j.val
        omega
      change j ∈ T i
      simp only [T, Finset.mem_insert, Finset.mem_singleton]
      by_cases he : j.val = first i
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext (by omega : j.val = first i+1))
  change finrank K ↥(⨆ i, coordinateSpan b (T i : Set (Fin n))) = d
  rw [coordinateSpan_iSup, hU, finrank_coordinateSpan_finset]
  simp only [J, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rfl

theorem interpolates_height_one [FiniteDimensional K V] {q : ℕ}
    (hq : 0 < q) (hV : finrank K V = q+1) : InterpolatesIn K V q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  intro r
  have hn : finrank K (⋀[K]^(finrank K V) V) = 1 := by
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  let vol := (nonempty_linearEquiv_of_finrank_eq_one (R := K) hn).some.symm
  let e := complementDuality vol hV.symm
  let e₁ := oneEquiv K (Dual K V)
  have hD : finrank K (Dual K V) = k.succ+1 := Subspace.dual_finrank_eq.trans hV
  obtain ⟨Z, hZ, hR⟩ := exists_two_plane_span (K := K) (V := Dual K V) (by omega) r
  let W : Fin r → Submodule K V := fun i => (Z i).dualCoannihilator
  have hW (i : Fin r) : finrank K (W i) = k := by
    have hs := Subspace.finrank_add_finrank_dualCoannihilator_eq (Z i)
    rw [hZ i] at hs
    change 2 + finrank K (W i) = finrank K V at hs
    omega
  refine ⟨W, hW, ?_⟩
  have hm (i : Fin r) : (cone (k+1) (W i)).map (e.trans e₁).toLinearMap = Z i := by
    change (degreeFiltration (W i) (k+1) k).map (e₁.toLinearMap.comp e.toLinearMap) = _
    rw [degreeFiltration_succ, Submodule.map_comp]
    have hh := map_cone_complementDuality vol hV.symm (W i) (hW i)
    change (wedgePiece (W i) k).map e.toLinearMap = _ at hh
    rw [hh, show W i = (Z i).dualCoannihilator from rfl,
      Subspace.dualCoannihilator_dualAnnihilator_eq, powerPiece_eq_range,
      ← LinearMap.range_comp, oneEquiv_naturality, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (oneEquiv K (Z i)).surjective, Submodule.map_top,
      Submodule.range_subtype]
  calc
    finrank K ↥(⨆ i, cone (k+1) (W i)) =
        finrank K ↥((⨆ i, cone (k+1) (W i)).map (e.trans e₁).toLinearMap) :=
      ((e.trans e₁).finrank_map_eq _).symm
    _ = _ := by
      rw [Submodule.map_iSup, show (⨆ i, (cone (k+1) (W i)).map (e.trans e₁).toLinearMap)
        = (⨆ i, Z i) from iSup_congr hm]
      rw [hR, hD, hV, Nat.choose_symm_add (a := k+1) (b := 1), Nat.choose_one_right,
        show k.succ+1-(k.succ-1)=2 by omega, mul_comm]

/-- Both height two and all orders follow from complement duality and
exterior-square interpolation. -/
theorem interpolates_height_two [FiniteDimensional K V] {q : ℕ}
    (hq : 4 ≤ q) (hV : finrank K V = q+2) : InterpolatesIn K V q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  intro r
  have hD : finrank K (Dual K V) = k+1+2 := Subspace.dual_finrank_eq.trans hV
  have hn : finrank K (⋀[K]^(finrank K V) V) = 1 := by
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  let vol := (nonempty_linearEquiv_of_finrank_eq_one (R := K) hn).some.symm
  let e := complementDuality vol hV.symm
  have hd3 : 3 ≤ finrank K (Dual K V) := by omega
  obtain ⟨_, l, hl, hL⟩ := ExteriorSquare.square_interpolation (K := K) hd3 r
  rw [ite_eq_right (fun hh => by omega)] at hL
  let Z : Fin r → ExteriorSquare.Plane K (Dual K V) := fun i => l.get (Fin.cast hl.symm i)
  have hZ : (⨆ i, powerPiece (Z i).val 2) = ExteriorSquare.spanPlanes l := by
    rw [ExteriorSquare.spanPlanes_eq_iSup]
    exact ((Fin.castOrderIso hl.symm).toEquiv.iSup_congr fun _ => rfl)
  let W : Fin r → Submodule K V := fun i => (Z i).val.dualCoannihilator
  have hW (i : Fin r) : finrank K (W i) = k := by
    have hs := Subspace.finrank_add_finrank_dualCoannihilator_eq (Z i).val
    have hz := (Z i).property
    rw [hz] at hs
    change 3 + finrank K (W i) = finrank K V at hs
    omega
  refine ⟨W, hW, ?_⟩
  have hm (i : Fin r) : (cone (k+1) (W i)).map e.toLinearMap = powerPiece (Z i).val 2 := by
    change (degreeFiltration (W i) (k+1) k).map e.toLinearMap = _
    rw [degreeFiltration_succ]
    have hh := map_cone_complementDuality vol hV.symm (W i) (hW i)
    change (wedgePiece (W i) k).map e.toLinearMap = _ at hh
    rw [hh]
    rw [show W i = (Z i).val.dualCoannihilator from rfl,
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  calc
    finrank K ↥(⨆ i, cone (k+1) (W i)) =
        finrank K ↥((⨆ i, cone (k+1) (W i)).map e.toLinearMap) :=
      (e.finrank_map_eq _).symm
    _ = _ := by
      rw [Submodule.map_iSup]
      rw [show (⨆ i, (cone (k+1) (W i)).map e.toLinearMap) =
        (⨆ i, powerPiece (Z i).val 2) from iSup_congr hm]
      rw [hZ, hL, hD, hV]
      rw [Nat.choose_symm_add (a := k+1) (b := 2), show k.succ+2-(k.succ-1)=3 by omega, mul_comm]

theorem iSup_partition {E : Type*} [CompleteLattice E] {r s : ℕ}
    (f : Fin (r+s) → E) :
    (⨆ i, f i) = (⨆ i : Fin r, f (i.castAdd s)) ⊔ (⨆ i : Fin s, f (i.natAdd r)) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    exact Fin.addCases
      (fun j => (le_iSup (fun j : Fin r => f (j.castAdd s)) j).trans le_sup_left)
      (fun j => (le_iSup (fun j : Fin s => f (j.natAdd r)) j).trans le_sup_right) i
  · exact sup_le
      (iSup_le fun i => le_iSup f (i.castAdd s))
      (iSup_le fun i => le_iSup f (i.natAdd r))

theorem finrank_sup_bound {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (A B : Submodule K E) :
    finrank K ↥(A ⊔ B) ≤ finrank K A + finrank K B := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

theorem finrank_iSup_fin_le {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {r d : ℕ} (F : Fin r → Submodule K E) (hF : ∀ i, finrank K (F i) ≤ d) :
    finrank K ↥(⨆ i, F i) ≤ r*d := by
  induction r with
  | zero =>
    rw [iSup_of_empty, finrank_bot, zero_mul]
  | succ r ih =>
    rw [iSup_partition (r := r) (s := 1)]
    have hr := ih (fun j => F (j.castAdd 1)) (fun j => hF _)
    have h₁ : (⨆ j : Fin 1, F (j.natAdd r)) = F ((0 : Fin 1).natAdd r) :=
      iSup_unique _
    have hle := finrank_sup_bound (⨆ j : Fin r, F (j.castAdd 1)) (F ((0 : Fin 1).natAdd r))
    rw [h₁, Nat.succ_mul]
    exact hle.trans (Nat.add_le_add hr (hF _))

theorem finrank_cone_coord {q h : ℕ} (hq : 0 < q)
    (W : Submodule K (ExteriorSquare.Coord K (q+h))) (hW : finrank K W = q-1) :
    finrank K (cone q W) = h+1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have he : cone (k+1) W = wedgePiece W k := degreeFiltration_succ W k
  change finrank K W = k at hW
  rw [he, finrank_cone W hW, ExteriorSquare.finrank_coord]
  omega

/-- A model of one parent order on a common polynomial parameter space.
Separate child-rank witnesses yield one actual parent cone configuration. -/
theorem cone_order_of_trace_matrices [Infinite K]
    {L R : Type*} [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
    [FiniteDimensional K L] [FiniteDimensional K R]
    {σ m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    {q r l t : ℕ} {ok : (σ → K) → Prop}
    (A : Matrix m n (MvPolynomial σ K)) (B : Matrix m' n' (MvPolynomial σ K))
    (S : (σ → K) → Submodule K (L × R))
    (W : (σ → K) → Fin r → Submodule K V) (j : (L × R) →ₗ[K] (⋀[K]^q V))
    (hj : Function.Injective j) (hok : PolynomialRank.Generic ok)
    (hA : ∃ x, l ≤ (A.map (MvPolynomial.eval x)).rank)
    (hB : ∃ x, t ≤ (B.map (MvPolynomial.eval x)).rank)
    (hmodel : ∀ x, ok x →
      (∀ i, finrank K (W x i) = q-1) ∧
      (S x).map j ≤ (⨆ i, cone q (W x i)) ∧
      (A.map (MvPolynomial.eval x)).rank ≤ finrank K (leftTrace (S x)) ∧
      (B.map (MvPolynomial.eval x)).rank ≤ finrank K (rightTrace (S x)))
    [FiniteDimensional K V] :
    ∃ x, ok x ∧ (∀ i, finrank K (W x i) = q-1) ∧
      l+t ≤ finrank K ↥(⨆ i, cone q (W x i)) := by
  obtain ⟨x, hx, hr⟩ := simultaneous_parent_rank A B S hok hA hB
    (fun y hy => (hmodel y hy).2.2)
  obtain ⟨hw, hspan, _⟩ := hmodel x hx
  have he := (Submodule.equivMapOfInjective j hj (S x)).finrank_eq
  exact ⟨x, hx, hw, (hr.trans_eq he).trans (Submodule.finrank_mono hspan)⟩

/-- The two critical orders required from a geometric hyperplane construction. -/
def CriticalWitnesses (K : Type*) [Field K] (q h : ℕ) : Prop :=
  let H := ExteriorSquare.Coord K (q+h)
  (∃ W : Fin (lower q h) → Submodule K H, (∀ i, finrank K (W i) = q-1) ∧
    lower q h*(h+1) ≤ finrank K ↥(⨆ i, cone q (W i))) ∧
  (∃ W : Fin (upper q h) → Submodule K H, (∀ i, finrank K (W i) = q-1) ∧
    ambientDim q h ≤ finrank K ↥(⨆ i, cone q (W i)))

/-- Independence descends from the lower critical order, and filling
persists after padding the upper critical configuration. -/
theorem interpolates_of_critical {q h : ℕ} (hq : 0 < q)
    (hc : CriticalWitnesses K q h) : Interpolates K q h := by
  intro r
  let H := ExteriorSquare.Coord K (q+h)
  have hdim : finrank K (⋀[K]^q H) = ambientDim q h := by
    rw [exteriorPower.finrank_eq, ExteriorSquare.finrank_coord]
    rfl
  have hnom {s : ℕ} (W : Fin s → Submodule K H) (hW : ∀ i, finrank K (W i) = q-1) :
      finrank K ↥(⨆ i, cone q (W i)) ≤ s*(h+1) :=
    finrank_iSup_fin_le _ fun i => (finrank_cone_coord hq (W i) (hW i)).le
  have hamb (S : Submodule K (⋀[K]^q H)) : finrank K S ≤ ambientDim q h :=
    S.finrank_le.trans_eq hdim
  change ∃ W : Fin r → Submodule K H, (∀ i, finrank K (W i) = q-1) ∧
    finrank K ↥(⨆ i, cone q (W i)) =
      min (r*(finrank K H-(q-1))) ((finrank K H).choose q)
  rw [ExteriorSquare.finrank_coord, show q+h-(q-1)=h+1 by omega]
  change ∃ W : Fin r → Submodule K H, (∀ i, finrank K (W i) = q-1) ∧
    finrank K ↥(⨆ i, cone q (W i)) = min (r*(h+1)) (ambientDim q h)
  obtain ⟨⟨W, hW, hL⟩, ⟨Z, hZ, hR⟩⟩ := hc
  by_cases hr : r ≤ lower q h
  · let s := lower q h-r
    let e := (Fin.castOrderIso (show r+s=lower q h by dsimp [s]; omega)).toEquiv
    let A : Fin r → Submodule K H := fun i => W (e (i.castAdd s))
    let B : Fin s → Submodule K H := fun i => W (e (i.natAdd r))
    have hW' : (⨆ i, cone q (W i)) = (⨆ i, cone q (A i)) ⊔ (⨆ i, cone q (B i)) := by
      rw [← e.iSup_congr (fun _ => rfl : ∀ i, cone q (W (e i)) = cone q (W (e i)))]
      exact iSup_partition (fun i => cone q (W (e i)))
    rw [hW'] at hL
    have hsum := hL.trans (finrank_sup_bound (⨆ i, cone q (A i)) (⨆ i, cone q (B i)))
    have hb := hnom B (fun i => hW _)
    have ha := hnom A (fun i => hW _)
    have hmul : lower q h*(h+1) = r*(h+1)+s*(h+1) := by
      rw [← add_mul]
      exact congrArg (· * (h+1)) (show lower q h = r+s by dsimp [s]; omega)
    have hLo : lower q h*(h+1) ≤ ambientDim q h := Nat.div_mul_le_self _ _
    have hmin := (Nat.mul_le_mul_right (h+1) hr).trans hLo
    refine ⟨A, fun i => hW _, ?_⟩
    rw [min_eq_left hmin]
    omega
  · have hu : upper q h ≤ r := by
      by_cases he : overshoot q h = 0
      · rw [← lower_eq_upper_of_overshoot_zero he]
        omega
      · rw [← lower_add_one_eq_upper_of_overshoot_pos (Nat.pos_of_ne_zero he)]
        omega
    have hp : 0 < upper q h := by
      have he := ambient_le_upper q h
      have hm : 0 < ambientDim q h := Nat.choose_pos (Nat.le_add_right _ _)
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_mul] at he
      omega
    let Z' : Fin r → Submodule K H := fun i =>
      if hi : i.val < upper q h then Z ⟨i.val, hi⟩ else Z ⟨0, hp⟩
    have hZ' (i : Fin r) : finrank K (Z' i) = q-1 := by
      by_cases hi : i.val < upper q h
      · rw [show Z' i = Z ⟨i.val,hi⟩ from dite_eq_left hi]; exact hZ _
      · rw [show Z' i = Z ⟨0,hp⟩ from dite_eq_right hi]; exact hZ _
    have hle : (⨆ i, cone q (Z i)) ≤ ⨆ i, cone q (Z' i) := by
      apply iSup_le
      intro i
      have hi : Z' (Fin.castLE hu i) = Z i := dite_eq_left i.isLt
      rw [← hi]
      exact le_iSup (fun j => cone q (Z' j)) (Fin.castLE hu i)
    refine ⟨Z', hZ', ?_⟩
    rw [min_eq_right ((ambient_le_upper q h).trans (Nat.mul_le_mul_right _ hu))]
    exact (hamb _).antisymm (hR.trans (Submodule.finrank_mono hle))

/-- The codimension of a cone span with the predicted rank.
This is the degree-`q` quotient dimension once the ideal component
has been identified with the cone span. -/
theorem finrank_quotient_of_cone_rank [FiniteDimensional K V] {q r : ℕ}
    (W : Fin r → Submodule K V)
    (h : finrank K ↥(⨆ i, cone q (W i)) =
      min (r*(finrank K V-(q-1))) ((finrank K V).choose q)) :
    finrank K ((⋀[K]^q V) ⧸ (⨆ i, cone q (W i))) =
      (finrank K V).choose q - r*(finrank K V-(q-1)) := by
  have he := (⨆ i, cone q (W i) : Submodule K (⋀[K]^q V)).finrank_quotient_add_finrank
  rw [h, exteriorPower.finrank_eq] at he
  omega

/-- Cofactor interpolation in the dual space follows from cone interpolation
in the original space via the volume pairing. -/
theorem dual_cofactor_of_interpolates [FiniteDimensional K V] {q d : ℕ}
    (hq : 0 < q) (hV : q+d = finrank K V) (hi : InterpolatesIn K V q) (r : ℕ) :
    ∃ Z : Fin r → Submodule K (Dual K V), (∀ i, finrank K (Z i) = d+1) ∧
      finrank K ↥(⨆ i, powerPiece (Z i) d) = min (r*(d+1)) ((finrank K V).choose d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  obtain ⟨W, hW, hR⟩ := hi r
  let Z : Fin r → Submodule K (Dual K V) := fun i => (W i).dualAnnihilator
  have hZ (i : Fin r) : finrank K (Z i) = d+1 := by
    have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (W i)
    rw [hW i] at he
    change k.succ-1 + finrank K (Z i) = finrank K V at he
    omega
  refine ⟨Z, hZ, ?_⟩
  have hn : finrank K (⋀[K]^(finrank K V) V) = 1 := by
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  let vol := (nonempty_linearEquiv_of_finrank_eq_one (R := K) hn).some.symm
  let e := complementDuality vol hV
  have hm (i : Fin r) : (cone (k+1) (W i)).map e.toLinearMap = powerPiece (Z i) d := by
    change (degreeFiltration (W i) (k+1) k).map e.toLinearMap = _
    rw [degreeFiltration_succ]
    exact map_cone_complementDuality vol hV _ (hW i)
  have hs : (⨆ i, cone (k+1) (W i)).map e.toLinearMap = (⨆ i, powerPiece (Z i) d) := by
    rw [Submodule.map_iSup]
    exact iSup_congr hm
  rw [← hs, e.finrank_map_eq, hR, show finrank K V-(k.succ-1)=d+1 by omega,
    Nat.choose_symm_of_eq_add hV.symm]

/-- The nested induction uses only strictly smaller degrees or heights.
The sharp stationarity branch, remaining finite states, and the geometric
hyperplane step are explicit inputs. -/
theorem interpolates_of_hyperplane
    (stationarity : ∀ q h, 4 ≤ q → 3 ≤ h → Sharp q h → AuxiliaryIndependent K q h)
    (finite : ∀ q h, (q,h) ∈ witnessStates → AuxiliaryIndependent K q h)
    (step : ∀ q h, 4 ≤ q → 3 ≤ h → Admissible q h →
      Interpolates K q (h-1) → AuxiliaryIndependent K q h → CriticalWitnesses K q h) :
    ∀ q h, 4 ≤ q → Interpolates K q h := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ihq =>
    intro h hq
    induction h using Nat.strong_induction_on with
    | ind h ihh =>
      by_cases hbase : h ≤ 2
      · have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact interpolates_height_zero (by omega) (by rw [ExteriorSquare.finrank_coord, add_zero])
        · exact interpolates_height_one (by omega) (ExteriorSquare.finrank_coord K _)
        · exact interpolates_height_two hq (ExteriorSquare.finrank_coord K _)
      have hh : 3 ≤ h := by omega
      obtain ⟨ha, hs | hd | hf⟩ := arithmetic_dispatch hq hh
      all_goals apply interpolates_of_critical (by omega)
      all_goals apply step q h hq hh ha (ihh (h-1) (by omega))
      · exact stationarity q h hq hh hs
      · exact auxiliary_of_lower_degree hd (ihq (q-1) (by omega) h (by have := hd.1; omega))
      · exact finite q h hf

end

end PureCone
