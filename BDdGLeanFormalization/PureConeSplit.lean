module

public import BDdGLeanFormalization.PureConeArithmetic
public import BDdGLeanFormalization.PairedCones
public import BDdGLeanFormalization.ExteriorIncidence
public import BDdGLeanFormalization.PolynomialRank

/-! # Rank bounds for concrete hyperplane configurations -/

open Module Set Set.powersetCard exteriorPower exteriorPower.Hyperplane
open scoped Classical

namespace PureCone

@[expose] public section

variable {K L R : Type*} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup R] [Module K R]

/-- The actual left intersection, viewed in the left factor. -/
def leftTrace (S : Submodule K (L × R)) := S.comap (LinearMap.inl K L R)

/-- The actual right image of a subspace. -/
def rightTrace (S : Submodule K (L × R)) := S.map (LinearMap.snd K L R)

theorem finrank_trace [FiniteDimensional K L] [FiniteDimensional K R]
    (S : Submodule K (L × R)) :
    finrank K S = finrank K (leftTrace S) + finrank K (rightTrace S) := by
  let p := (LinearMap.snd K L R).comp S.subtype
  have hp : p.range = rightTrace S := by
    rw [show p = _ from rfl, LinearMap.range_comp, Submodule.range_subtype, rightTrace]
  have hk : p.ker.map S.subtype = (leftTrace S).map (LinearMap.inl K L R) := by
    rw [show p = _ from rfl, LinearMap.ker_comp, Submodule.map_comap_subtype, leftTrace,
      Submodule.map_comap_eq, LinearMap.ker_snd, inf_comm]
  have he := LinearMap.finrank_range_add_finrank_ker p
  rw [hp, ← Submodule.finrank_map_subtype_eq, hk,
    ← (Submodule.equivMapOfInjective (LinearMap.inl K L R) LinearMap.inl_injective
      (leftTrace S)).finrank_eq, add_comm] at he
  exact he.symm

/-- Pair of a stationary right block and a graph over a second right block. -/
def pairSpan (X Y : Submodule K R) (b : R →ₗ[K] L) : Submodule K (L × R) :=
  X.map (LinearMap.inr K L R) ⊔ ((b.domRestrict Y).prod Y.subtype).range

theorem pairSpan_eq_graphSum (X Y : Submodule K R) (b : R →ₗ[K] L) :
    pairSpan X Y b = GraphTransfer.graphSum (X := X × Y) ⊥ (X.subtype.coprod Y.subtype)
      ((b.domRestrict Y).comp (LinearMap.snd K X Y)) := by
  have h : X.map (LinearMap.inr K L R) = ((LinearMap.inr K L R).comp X.subtype).range := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [pairSpan, GraphTransfer.graphSum, Submodule.map_bot, bot_sup_eq, h,
    ← LinearMap.range_coprod]
  congr 1
  apply LinearMap.ext
  rintro ⟨x, y⟩
  exact Prod.ext (zero_add _) rfl

theorem rightTrace_pair (X Y : Submodule K R) (b : R →ₗ[K] L) :
    rightTrace (pairSpan X Y b) = X ⊔ Y := by
  rw [rightTrace, pairSpan_eq_graphSum, GraphTransfer.map_snd_graphSum,
    LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]

theorem leftTrace_pair (X Y : Submodule K R) (b : R →ₗ[K] L) :
    leftTrace (pairSpan X Y b) = (X ⊓ Y).map b := by
  rw [leftTrace, pairSpan_eq_graphSum, GraphTransfer.comap_inl_graphSum]
  exact GraphTransfer.paired_leftPart X Y b

section Exterior

variable {H ι : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- Pure-cone pair with an explicit adapted basis. Its common projected
exterior monomial maps to a single nonzero left line. -/
theorem paired_cone_traces [LinearOrder ι] (b : Basis ι K H)
    {k : ℕ} (s t : Finset ι) (hs : s.card = k) (ht : t.card = k)
    (hst : (s ∪ t).card = k+1) {u : ι} (hu : u ∉ s ∪ t) :
    let S := coordinateSpan b (s : Set ι)
    let T := coordinateSpan b (t : Set ι)
    let X := wedgePiece S k
    let Y := wedgePiece T k
    let B := wedgeRight (K := K) (k+1) (b u)
    let P := pairSpan X Y B
    wedgePiece (outside S 0) (k+1) ⊔ wedgePiece (outside T (b u)) (k+1) =
      P.map (join (k+1)) ∧
    rightTrace P = X ⊔ Y ∧
    leftTrace P = K ∙ B (b.exteriorPower (k+1) ⟨s ∪ t, hst⟩) ∧
    finrank K (leftTrace P) = 1 := by
  intro S T X Y B P
  have hs' : finrank K S = k := (finrank_coordinateSpan_finset b s).trans hs
  have ht' : finrank K T = k := (finrank_coordinateSpan_finset b t).trans ht
  have hx : wedgePiece (outside S 0) (k+1) =
      (X.map (LinearMap.inr K (⋀[K]^(k+1+1) H) _)).map (join (k+1)) := by
    rw [wedgePiece_outside_of_finrank_lt S 0 k (by omega), wedgeRight_zero]
    congr 1
    rw [GraphTransfer.graphSum, Submodule.map_bot, bot_sup_eq]
    have hr := LinearMap.range_comp X.subtype (LinearMap.inr K (⋀[K]^(k+1+1) H) _)
    rw [Submodule.range_subtype] at hr
    rw [← hr]
    congr 1
  have hy : wedgePiece (outside T (b u)) (k+1) =
      ((B.domRestrict Y).prod Y.subtype).range.map (join (k+1)) := by
    rw [wedgePiece_outside_of_finrank_lt T (b u) k (by omega), GraphTransfer.graphSum,
      Submodule.map_bot, bot_sup_eq]
  have hl : leftTrace P = K ∙ B (b.exteriorPower (k+1) ⟨s ∪ t, hst⟩) := by
    change leftTrace (pairSpan X Y B) = _
    rw [leftTrace_pair, show X ⊓ Y = _ from paired_right_intersection b s t hs ht hst,
      Submodule.map_span, Set.image_singleton]
  refine ⟨?_, rightTrace_pair X Y B, hl, ?_⟩
  · rw [hx, hy, ← Submodule.map_sup]
    rfl
  · rw [hl, finrank_span_singleton]
    exact wedgeRight_basis_ne_zero b ⟨s ∪ t, hst⟩ hu

/-- The transferred line is the radial exterior power of the support
obtained by adjoining the unused basis direction. -/
theorem paired_cone_radial_transfer [LinearOrder ι] (b : Basis ι K H)
    {k : ℕ} (s t : Finset ι) (hs : s.card = k) (ht : t.card = k)
    (hst : (s ∪ t).card = k+1) {u : ι} (hu : u ∉ s ∪ t) :
    let X := wedgePiece (coordinateSpan b (s : Set ι)) k
    let Y := wedgePiece (coordinateSpan b (t : Set ι)) k
    leftTrace (pairSpan X Y (wedgeRight (K := K) (k+1) (b u))) =
      powerPiece (coordinateSpan b (↑(insert u (s ∪ t)) : Set ι)) (k+2) := by
  intro X Y
  let U : powersetCard ι (k+1) := ⟨s ∪ t, hst⟩
  let J : powersetCard ι 1 := ⟨{u}, Finset.card_singleton _⟩
  have hd : Disjoint U.val J.val := Finset.disjoint_singleton_right.mpr hu
  let S := disjUnion hd
  have hS : S.val = insert u (s ∪ t) := by
    change (s ∪ t).disjUnion {u} hd = insert u (s ∪ t)
    rw [Finset.disjUnion_eq_union, Finset.union_singleton]
  have he : wedgeRight (K := K) (k+1) (b u) (b.exteriorPower (k+1) U) =
      (permOfDisjoint hd).sign • b.exteriorPower (k+2) S := by
    apply Subtype.ext
    rw [coe_wedgeRight, ← ExteriorAlgebra.basis_eq_coe_basis, ← exteriorBasis_singleton b u]
    change b.ExteriorAlgebra U.val * b.ExteriorAlgebra J.val = _
    rw [ExteriorAlgebra.basis_mul_of_disjoint b U J hd, ExteriorAlgebra.basis_eq_coe_basis]
    rfl
  have ht' := (paired_cone_traces b s t hs ht hst hu).2.2.1
  change leftTrace (pairSpan X Y _) = K ∙ wedgeRight (K := K) (k+1) (b u)
    (b.exteriorPower (k+1) U) at ht'
  rw [ht', ← hS, powerPiece_coordinate_top b S]
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_singleton_le_iff_mem, he]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [finrank_span_singleton (wedgeRight_basis_ne_zero b U hu),
      finrank_span_singleton ((b.exteriorPower (k+2)).ne_zero S)]

/-- The pair has exactly one shared right direction and loses no dimension
in the parent configuration. -/
theorem paired_cone_finrank [LinearOrder ι] (b : Basis ι K H)
    {k : ℕ} (s t : Finset ι) (hs : s.card = k) (ht : t.card = k)
    (hst : (s ∪ t).card = k+1) {u : ι} (hu : u ∉ s ∪ t) :
    let X := wedgePiece (coordinateSpan b (s : Set ι)) k
    let Y := wedgePiece (coordinateSpan b (t : Set ι)) k
    let P := pairSpan X Y (wedgeRight (K := K) (k+1) (b u))
    finrank K (rightTrace P) + 1 = 2*(finrank K H-k) ∧
      finrank K P = 2*(finrank K H-k) := by
  intro X Y P
  obtain ⟨_, hR, _, hL⟩ := paired_cone_traces b s t hs ht hst hu
  have hX : finrank K X = finrank K H-k :=
    finrank_cone _ ((finrank_coordinateSpan_finset b s).trans hs)
  have hY : finrank K Y = finrank K H-k :=
    finrank_cone _ ((finrank_coordinateSpan_finset b t).trans ht)
  have hI : finrank K ↥(X ⊓ Y) = 1 := by
    rw [show X ⊓ Y = _ from paired_right_intersection b s t hs ht hst,
      finrank_span_singleton]
    exact (b.exteriorPower (k+1)).ne_zero _
  have hh := Submodule.finrank_sup_add_finrank_inf_eq X Y
  change rightTrace P = X ⊔ Y at hR
  change finrank K (leftTrace P) = 1 at hL
  rw [hX, hY, hI, ← hR] at hh
  exact ⟨by omega, by rw [finrank_trace, hL, add_comm]; omega⟩


set_option maxHeartbeats 500000 in
/-- The pair gadget applies to any independent frame, with the two supporting
sets and the unused vector specified in the frame's original labels. -/
theorem paired_cone_of_frame {J : Type*} [DecidableEq J] (v : J → H) (hv : LinearIndependent K v)
    {k : ℕ} (s t : Finset J) (hs : s.card = k) (ht : t.card = k)
    (hst : (s ∪ t).card = k+1) {u : J} (hu : u ∉ s ∪ t) :
    let S := Submodule.span K (v '' (s : Set J))
    let T := Submodule.span K (v '' (t : Set J))
    let X := wedgePiece S k
    let Y := wedgePiece T k
    let P := pairSpan X Y (wedgeRight (K := K) (k+1) (v u))
    wedgePiece (outside S 0) (k+1) ⊔ wedgePiece (outside T (v u)) (k+1) =
      P.map (join (k+1)) ∧
    rightTrace P = X ⊔ Y ∧ finrank K (leftTrace P) = 1 ∧
    finrank K (rightTrace P) + 1 = 2*(finrank K H-k) := by
  let h := hv.linearIndepOn_id
  let b := Basis.extend h
  let I := h.extend (Set.subset_univ (Set.range v))
  let lo : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let _ : DecidableEq I := lo.toDecidableEq
  let e : J ↪ I := ⟨fun j => ⟨v j, h.subset_extend _ (Set.mem_range_self j)⟩,
    fun _ _ hj => hv.injective (congrArg Subtype.val hj)⟩
  have he (j : J) : b (e j) = v j := Basis.extend_apply_self h (e j)
  have hspan (f : Finset J) :
      coordinateSpan b (↑(f.map e) : Set I) = Submodule.span K (v '' (f : Set J)) := by
    rw [coordinateSpan, Finset.coe_map, Set.image_image]
    congr 1
    exact congrArg (fun w : J → H => w '' (f : Set J)) (funext he)
  have hu' : e u ∉ s.map e ∪ t.map e := by simpa using hu
  have hc : (s.map e ∪ t.map e).card = k+1 := by rw [← Finset.map_union, Finset.card_map, hst]
  obtain ⟨hm, hR, _, hL⟩ := paired_cone_traces (ι := I) b (s.map e) (t.map e)
    ((Finset.card_map (f := e)).trans hs) ((Finset.card_map (f := e)).trans ht) hc hu'
  have hr := (paired_cone_finrank (ι := I) b (s.map e) (t.map e)
    ((Finset.card_map (f := e)).trans hs) ((Finset.card_map (f := e)).trans ht) hc hu').1
  dsimp only at hm hR hL hr ⊢
  rw [hspan s, hspan t, he] at hm hL hr
  rw [hspan s, hspan t, he] at hR
  exact ⟨hm, hR, hL, hr⟩

/-- The left trace of a full-frame pair is the radial line of all its
participating frame vectors, with the same indices as in the pair. -/
theorem paired_cone_radial_of_frame {J : Type*} [DecidableEq J]
    (v : J → H) (hv : LinearIndependent K v)
    {k : ℕ} (s t : Finset J) (hs : s.card = k) (ht : t.card = k)
    (hst : (s ∪ t).card = k+1) {u : J} (hu : u ∉ s ∪ t) :
    let S := Submodule.span K (v '' (s : Set J))
    let T := Submodule.span K (v '' (t : Set J))
    leftTrace (pairSpan (wedgePiece S k) (wedgePiece T k) (wedgeRight (k+1) (v u))) =
      powerPiece (Submodule.span K (v '' (↑(insert u (s ∪ t)) : Set J))) (k+2) := by
  intro S T
  let h := hv.linearIndepOn_id
  let b := Basis.extend h
  let I := h.extend (Set.subset_univ (Set.range v))
  let lo : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let _ : DecidableEq I := lo.toDecidableEq
  let e : J ↪ I := ⟨fun j => ⟨v j, h.subset_extend _ (Set.mem_range_self j)⟩,
    fun _ _ hj => hv.injective (congrArg Subtype.val hj)⟩
  have he (j : J) : b (e j) = v j := Basis.extend_apply_self h (e j)
  have hspan (f : Finset J) :
      coordinateSpan b (↑(f.map e) : Set I) = Submodule.span K (v '' (f : Set J)) := by
    rw [coordinateSpan, Finset.coe_map, Set.image_image]
    congr 1
    exact congrArg (fun w : J → H => w '' (f : Set J)) (funext he)
  have hu' : e u ∉ s.map e ∪ t.map e := by simpa using hu
  have hc : (s.map e ∪ t.map e).card = k+1 := by rw [← Finset.map_union, Finset.card_map, hst]
  have hp := paired_cone_radial_transfer (ι := I) b (s.map e) (t.map e)
    ((Finset.card_map (f := e)).trans hs) ((Finset.card_map (f := e)).trans ht) hc hu'
  dsimp only at hp
  rw [← Finset.map_union, ← Finset.map_insert, hspan, hspan, hspan, he] at hp
  exact hp

set_option maxHeartbeats 650000 in
/-- Any prescribed radial line in the left exterior power can be obtained
from one paired outside configuration. -/
theorem exists_pair_for_radial {k : ℕ} (hk : 1 ≤ k) (U : Submodule K H)
    (hU : finrank K U = k+2) :
    ∃ S T : Submodule K H, ∃ u : H, finrank K S = k ∧ finrank K T = k ∧
      leftTrace (pairSpan (wedgePiece S k) (wedgePiece T k) (wedgeRight (k+1) u)) =
        powerPiece U (k+2) := by
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl U
  let α := Fin (k+2)
  let β := Fin (finrank K C)
  let bU : Basis α K U := finBasisOfFinrankEq K U hU
  let bC : Basis β K C := finBasis K C
  let b : Basis (α ⊕ β) K H := (bU.prod bC).map (U.prodEquivOfIsCompl C hC)
  let lo : LinearOrder (α ⊕ β) := IsWellOrder.linearOrder WellOrderingRel
  let _ : DecidableEq (α ⊕ β) := lo.toDecidableEq
  let u : α := ⟨0, by omega⟩
  let x : α := ⟨1, by omega⟩
  let y : α := ⟨2, by omega⟩
  have hxu : x ≠ u := by intro h; have he : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  have hyu : y ≠ u := by intro h; have he : (2 : ℕ) = 0 := congrArg Fin.val h; omega
  have hxy : x ≠ y := by intro h; have he : (1 : ℕ) = 2 := congrArg Fin.val h; omega
  let E : α ↪ α ⊕ β := Function.Embedding.inl
  let A : Finset α := Finset.univ.erase u
  let s := (A.erase x).map E
  let t := (A.erase y).map E
  have hA : A.card = k+1 := by simp [A, α]
  have hs : s.card = k := by
    rw [Finset.card_map, Finset.card_erase_of_mem (by simp [A,hxu]), hA]
    rfl
  have ht : t.card = k := by
    rw [Finset.card_map, Finset.card_erase_of_mem (by simp [A,hyu]), hA]
    rfl
  have hst : s ∪ t = A.map E := by
    rw [← Finset.map_union]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · tauto
    · intro hi
      by_cases hx : i = x
      · exact Or.inr ⟨hx ▸ hxy, hi⟩
      · exact Or.inl ⟨hx, hi⟩
  have hu : E u ∉ s ∪ t := by rw [hst]; simp [A]
  have hfull : (↑(insert (E u) (s ∪ t)) : Set (α ⊕ β)) = Set.range Sum.inl := by
    rw [hst, ← Finset.map_insert, show insert u A = Finset.univ by simp [A]]
    ext i
    simp [E]
  refine ⟨coordinateSpan b (s : Set (α ⊕ β)), coordinateSpan b (t : Set (α ⊕ β)),
    b (E u), (finrank_coordinateSpan_finset b s).trans hs,
    (finrank_coordinateSpan_finset b t).trans ht, ?_⟩
  rw [paired_cone_radial_transfer b s t hs ht (by rw [hst, Finset.card_map, hA]) hu,
    hfull, coordinateSpan_adaptedBasis U hC bU bC]


end Exterior

theorem outsideCount_pos {q h : ℕ} (ha : Admissible q h) (he : 0 < overshoot q h) :
    0 < outsideCount q h := by
  have hu := lower_add_one_eq_upper_of_overshoot_pos he
  unfold Admissible at ha
  unfold outsideCount
  omega

theorem lower_projected_budget {q h : ℕ} (hq : 0 < q) (ha : Admissible q h)
    (he : 0 < overshoot q h) :
    (projectedBudget q h + insideCount q h - (h+1)) + leftDim q h =
      lower q h * (h+1) ∧ projectedBudget q h + insideCount q h - (h+1) < rightDim q h := by
  have hc := outsideCount_pos ha he
  have hp : h+1 ≤ projectedBudget q h := by
    unfold projectedBudget
    have hh : h+1 ≤ outsideCount q h*(h+1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (h+1) (show 1 ≤ outsideCount q h from hc)
    exact hh.trans (Nat.le_add_left _ _)
  have hh := overshoot_le q h
  have hb := budget_eq hq ha
  have hu := upper_mul_eq q h
  rw [← lower_add_one_eq_upper_of_overshoot_pos he, add_mul, one_mul, pascal hq] at hu
  omega

/-- The deterministic rank conclusion for the upper critical configuration.
Both child hypotheses refer to one actual split span. -/
theorem upper_critical_of_traces [FiniteDimensional K L] [FiniteDimensional K R]
    {q h : ℕ} (hq : 0 < q) (S : Submodule K (L × R))
    (hL : leftDim q h ≤ finrank K (leftTrace S))
    (hR : rightDim q h ≤ finrank K (rightTrace S)) :
    ambientDim q h ≤ finrank K S := by
  rw [pascal hq, finrank_trace]
  exact Nat.add_le_add hL hR

/-- The deterministic rank conclusion after deleting one ordinary outside cone. -/
theorem lower_critical_of_traces [FiniteDimensional K L] [FiniteDimensional K R]
    {q h : ℕ} (hq : 0 < q) (ha : Admissible q h) (he : 0 < overshoot q h)
    (S : Submodule K (L × R)) (hL : leftDim q h ≤ finrank K (leftTrace S))
    (hR : projectedBudget q h + insideCount q h - (h+1) ≤ finrank K (rightTrace S)) :
    lower q h * (h+1) ≤ finrank K S := by
  rw [← (lower_projected_budget hq ha he).1, add_comm, finrank_trace]
  exact Nat.add_le_add hL hR

/-- Witnesses for the two inequalities may be found separately on one common
polynomial parameter space. Multiplying their nonvanishing conditions yields
one evaluation that also satisfies the supplied generic frame constraints. -/
theorem simultaneous_child_ranks [Infinite K] {σ m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n (MvPolynomial σ K)) (B : Matrix m' n' (MvPolynomial σ K))
    {l r : ℕ} {ok : (σ → K) → Prop} (hok : PolynomialRank.Generic ok)
    (hl : ∃ x, l ≤ (A.map (MvPolynomial.eval x)).rank)
    (hr : ∃ x, r ≤ (B.map (MvPolynomial.eval x)).rank) :
    ∃ x, ok x ∧ l ≤ (A.map (MvPolynomial.eval x)).rank ∧
      r ≤ (B.map (MvPolynomial.eval x)).rank := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  exact (hok.and ((PolynomialRank.generic_rank_ge A hx).and
    (PolynomialRank.generic_rank_ge B hy))).exists

/-- A single polynomial parameter choice supplies the rank of the actual
parent span once the two matrices are related to its traces. -/
theorem simultaneous_parent_rank [Infinite K] [FiniteDimensional K L] [FiniteDimensional K R]
    {σ m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n (MvPolynomial σ K)) (B : Matrix m' n' (MvPolynomial σ K))
    (S : (σ → K) → Submodule K (L × R))
    {l r : ℕ} {ok : (σ → K) → Prop} (hok : PolynomialRank.Generic ok)
    (hl : ∃ x, l ≤ (A.map (MvPolynomial.eval x)).rank)
    (hr : ∃ x, r ≤ (B.map (MvPolynomial.eval x)).rank)
    (htrace : ∀ x, ok x →
      (A.map (MvPolynomial.eval x)).rank ≤ finrank K (leftTrace (S x)) ∧
      (B.map (MvPolynomial.eval x)).rank ≤ finrank K (rightTrace (S x))) :
    ∃ x, ok x ∧ l+r ≤ finrank K (S x) := by
  obtain ⟨x, hx, hxL, hxR⟩ := simultaneous_child_ranks A B hok hl hr
  obtain ⟨hL, hR⟩ := htrace x hx
  exact ⟨x, hx, by rw [finrank_trace]; exact Nat.add_le_add (hxL.trans hL) (hxR.trans hR)⟩

end

end PureCone
