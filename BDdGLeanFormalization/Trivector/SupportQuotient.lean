module

public import BDdGLeanFormalization.ExteriorIncidence
public import Mathlib.Data.Finset.Sum
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Exterior support classes and rank gluing -/

open Module Set exteriorPower

namespace Trivector

@[expose] public section

variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]

/-- Rank-nullity for the restriction to a subspace, with its kernel expressed in the ambient space. -/
theorem finrank_map_add_trace [FiniteDimensional K V] (f : V →ₗ[K] Y) (S : Submodule K V) :
    finrank K S = finrank K (S.map f) + finrank K ↥(S ⊓ f.ker) := by
  let g := f.comp S.subtype
  have hr : g.range = S.map f := by rw [show g = _ from rfl, LinearMap.range_comp, Submodule.range_subtype]
  have hk : g.ker.map S.subtype = S ⊓ f.ker := by
    rw [show g = _ from rfl, LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hr, ← Submodule.finrank_map_subtype_eq, hk] at h
  exact h.symm

theorem rank_glue [FiniteDimensional K V] (f : V →ₗ[K] Y) (S T : Submodule K V)
    (hT : T ≤ S ⊓ f.ker) :
    finrank K (S.map f) + finrank K T ≤ finrank K S := by
  rw [finrank_map_add_trace f S]
  exact Nat.add_le_add_left (Submodule.finrank_mono hT) _

theorem codimension_le_of_full_image [FiniteDimensional K V] (f : V →ₗ[K] Y)
    (S T : Submodule K V) (hT : T ≤ S ⊓ f.ker) (hS : S.map f = f.range) :
    finrank K V - finrank K S ≤ finrank K f.ker - finrank K T := by
  have ht := rank_glue f S T hT
  rw [hS] at ht
  have hv := f.finrank_range_add_finrank_ker
  omega

section CoordinateQuotient

variable {ι : Type*} (b : Basis ι K V) (P : Set ι)

/-- Keep just the coordinates in `P`. -/
noncomputable def keepCoordinates : V →ₗ[K] (P → K) :=
  LinearMap.pi fun i => b.coord i.val

theorem keepCoordinates_ker : (keepCoordinates b P).ker = coordinateSpan b Pᶜ := by
  ext v
  rw [LinearMap.mem_ker, coordinateSpan, Basis.mem_span_image]
  constructor
  · intro h i hi
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hi) (congrFun h ⟨i, by simpa using hn⟩)
  · intro h
    ext i
    change b.repr v i = 0
    by_contra hn
    exact (h (Finsupp.mem_support_iff.mpr hn)) i.property

theorem keepCoordinates_surjective [Fintype ι] : Function.Surjective (keepCoordinates b P) := by
  classical
  intro w
  refine ⟨b.equivFun.symm (fun i => if hi : i ∈ P then w ⟨i,hi⟩ else 0), ?_⟩
  ext i
  change b.equivFun (b.equivFun.symm _) i = _
  rw [LinearEquiv.apply_symm_apply, dite_eq_left i.property]

/-- The coordinate model of the quotient by the discarded supports. -/
noncomputable def quotientCoordinates [Fintype ι] :
    (V ⧸ coordinateSpan b Pᶜ) ≃ₗ[K] (P → K) :=
  keepCoordinates_ker b P ▸
    (keepCoordinates b P).quotKerEquivOfSurjective (keepCoordinates_surjective b P)

theorem coordinateSpan_union (Q : Set ι) :
    coordinateSpan b (P ∪ Q) = coordinateSpan b P ⊔ coordinateSpan b Q := by
  rw [coordinateSpan, Set.image_union, Submodule.span_union]
  rfl

theorem coordinateSpan_disjoint {Q : Set ι} (h : Disjoint P Q) :
    Disjoint (coordinateSpan b P) (coordinateSpan b Q) := by
  rw [disjoint_iff, coordinateSpan_inf, h.eq_bot]
  simp [coordinateSpan]

/-- The spans of a partition of basis labels are independent as subspaces. -/
theorem coordinateSpans_iSupIndep {J : Type*} (b : Basis ι K V) (f : ι → J) :
    iSupIndep (fun j : J => coordinateSpan b {i | f i = j}) := by
  intro j
  have h : Disjoint {i | f i=j} {i | f i≠j} :=
    Set.disjoint_left.mpr fun _ hi hj => hj hi
  refine (coordinateSpan_disjoint b _ h).mono_right ?_
  refine iSup_le fun k => iSup_le fun hk => ?_
  apply (coordinateSpan_le b).mpr
  intro i hi
  exact basis_mem_coordinateSpan b (show f i ≠ j from fun he => hk (hi.symm.trans he))

/-- The span of all support classes is the entire exterior power. -/
theorem coordinateSpans_iSup {J : Type*} (b : Basis ι K V) (f : ι → J) :
    (⨆ j : J, coordinateSpan b {i | f i = j}) = ⊤ := by
  rw [coordinateSpan_iSup]
  have he : (⋃ j : J, {i | f i = j}) = Set.univ := by
    ext i
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_iUnion.mpr ⟨f i,rfl⟩⟩
  rw [he, coordinateSpan, Set.image_univ, Basis.span_eq]

/-- Restriction from the coordinates of the first quotient to a smaller retained set. -/
def forgetCoordinates {P Q : Set ι} (h : Q ⊆ P) : (P → K) →ₗ[K] (Q → K) :=
  LinearMap.pi fun i => LinearMap.proj ⟨i.val, h i.property⟩

theorem forgetCoordinates_comp {P Q : Set ι} (h : Q ⊆ P) :
    (forgetCoordinates (K := K) h).comp (keepCoordinates b P) = keepCoordinates b Q := rfl

theorem forgetCoordinates_surjective {P Q : Set ι} (h : Q ⊆ P) :
    Function.Surjective (forgetCoordinates (K := K) h) := by
  classical
  intro w
  exact ⟨fun i => if hi : i.val ∈ Q then w ⟨i,hi⟩ else 0, by
    funext i
    change (if hi : i.val ∈ Q then w ⟨i.val,hi⟩ else 0) = w i
    rw [dite_eq_left i.property]⟩

theorem forgetCoordinates_ker [Fintype ι] {P Q : Set ι} (h : Q ⊆ P) :
    (forgetCoordinates (K := K) h).ker = (coordinateSpan b Qᶜ).map (keepCoordinates b P) := by
  rw [← keepCoordinates_ker]
  apply le_antisymm
  · intro x hx
    obtain ⟨v,rfl⟩ := keepCoordinates_surjective b P x
    exact ⟨v, hx, rfl⟩
  · rintro x ⟨v,hv,rfl⟩
    exact hv

end CoordinateQuotient

section ThreeBlocks

variable {α β γ : Type*}

/-- The labels of exterior basis monomials of one multidegree, for the
ambient label set `α ⊕ (β ⊕ γ)`. -/
def BlockDegree (q a b c : ℕ) :=
  {s : Set.powersetCard (α ⊕ (β ⊕ γ)) q //
    s.val.toLeft.card = a ∧ s.val.toRight.toLeft.card = b ∧ s.val.toRight.toRight.card = c}

/-- A support of fixed multidegree is exactly a tuple of the three individual supports. -/
def blockDegreeEquiv {q a b c : ℕ} (hq : a+b+c=q) :
    BlockDegree (α := α) (β := β) (γ := γ) q a b c ≃
      Set.powersetCard α a × Set.powersetCard β b × Set.powersetCard γ c where
  toFun s := (⟨s.val.val.toLeft, s.property.1⟩,
    ⟨s.val.val.toRight.toLeft, s.property.2.1⟩, ⟨s.val.val.toRight.toRight, s.property.2.2⟩)
  invFun u := by
    refine ⟨⟨u.1.val.disjSum (u.2.1.val.disjSum u.2.2.val), ?_⟩, ?_⟩
    · rw [Set.powersetCard.mem_iff, Finset.card_disjSum, Finset.card_disjSum, Set.powersetCard.card_eq, Set.powersetCard.card_eq, Set.powersetCard.card_eq,
        ← add_assoc, hq]
    · simp [Set.powersetCard.card_eq]
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    simp [Finset.toLeft_disjSum_toRight]
  right_inv := by
    rintro ⟨x,y,z⟩
    simp

variable [Fintype α] [Fintype β] [Fintype γ]

theorem card_blockDegree {q a b c : ℕ} (hq : a+b+c=q) :
    Nat.card (BlockDegree (α := α) (β := β) (γ := γ) q a b c) =
      (Fintype.card α).choose a * (Fintype.card β).choose b * (Fintype.card γ).choose c := by
  classical
  rw [Nat.card_congr (blockDegreeEquiv hq), Nat.card_prod, Nat.card_prod,
    Set.powersetCard.card, Set.powersetCard.card, Set.powersetCard.card]
  simp only [Nat.card_eq_fintype_card, mul_assoc]

end ThreeBlocks

section ExteriorQuotient

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Basis ι K V)

omit [Fintype ι] in
/-- Power pieces of coordinate spaces have the expected intersection. -/
theorem powerPiece_inf_coordinate (L P : Set ι) (q : ℕ) :
    powerPiece (coordinateSpan b L) q ⊓ powerPiece (coordinateSpan b P) q =
      powerPiece (coordinateSpan b (L ∩ P)) q := by
  rw [powerPiece_coordinateSpan, powerPiece_coordinateSpan, coordinateSpan_inf,
    powerPiece_coordinateSpan]
  congr 1
  ext s
  exact Set.subset_inter_iff.symm

omit [Fintype ι] in
/-- The exterior quotient by a sum of two coordinate powers retains exactly the
supports meeting both complements. -/
theorem ker_keep_two_complements (L P : Set ι) (q : ℕ) :
    (keepCoordinates (b.exteriorPower q)
      {s | ¬ (↑s.val : Set ι) ⊆ L ∧ ¬ (↑s.val : Set ι) ⊆ P}).ker =
      powerPiece (coordinateSpan b L) q ⊔ powerPiece (coordinateSpan b P) q := by
  rw [keepCoordinates_ker, powerPiece_coordinateSpan, powerPiece_coordinateSpan,
    ← coordinateSpan_union]
  congr 1
  ext s
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
  tauto

/-- In the two-stage quotient, the intermediate kernel is the image of the second
power piece. The image of its intersection with the first power piece is zero. -/
theorem kernel_two_stage (L P : Set ι) (q : ℕ) :
    let J : Set (Set.powersetCard ι q) := {s | ¬ (↑s.val : Set ι) ⊆ L}
    let I : Set (Set.powersetCard ι q) := {s | ¬ (↑s.val : Set ι) ⊆ L ∧ ¬ (↑s.val : Set ι) ⊆ P}
    (forgetCoordinates (K := K) (show I ⊆ J from fun _ h => h.1)).ker =
      (powerPiece (coordinateSpan b P) q).map (keepCoordinates (b.exteriorPower q) J) := by
  intro J I
  let f := keepCoordinates (b.exteriorPower q) J
  have hker := forgetCoordinates_ker (b.exteriorPower q) (show I ⊆ J from fun _ h => h.1)
  have h1 : f.ker = powerPiece (coordinateSpan b L) q := by
    rw [show f = _ from rfl, keepCoordinates_ker, powerPiece_coordinateSpan]
    congr 1
    ext s
    simp [J]
  have h2 : (keepCoordinates (b.exteriorPower q) I).ker =
      powerPiece (coordinateSpan b L) q ⊔ powerPiece (coordinateSpan b P) q :=
    ker_keep_two_complements b L P q
  rw [← keepCoordinates_ker, h2, ← h1, Submodule.map_sup] at hker
  change _ = f.ker.map f ⊔ _ at hker
  rw [show f.ker.map f = ⊥ from (LinearMap.le_ker_iff_map).1 le_rfl, bot_sup_eq] at hker
  exact hker

end ExteriorQuotient

end

end Trivector
