module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ReverseEnhancement
import Mathlib.Tactic

/-! Coordinate supports of the dual reverse cubic enhancement. -/

open Module exteriorPower Set

namespace BDD.GeneralDegree.CubicAlternative

open Multiway

@[expose] public section

abbrev ReverseAxes (s : ℕ) := (Ax s ⊕ Fin 1) ⊕ Fin 1

def reverseAxesEquiv (s : ℕ) : ReverseAxes s ≃ Fin (s*2+2) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv

local instance reverseAxesOrder (s : ℕ) : LinearOrder (ReverseAxes s) :=
  LinearOrder.lift' (reverseAxesEquiv s) (reverseAxesEquiv s).injective
local instance reverseAxesDecidableEq (s : ℕ) : DecidableEq (ReverseAxes s) :=
  (reverseAxesOrder s).toDecidableEq

def oldAxis {s : ℕ} (i : Ax s) : ReverseAxes s := .inl (.inl i)
def axisY (s : ℕ) : ReverseAxes s := .inl (.inr 0)
def axisZ (s : ℕ) : ReverseAxes s := .inr 0

universe u
variable (K : Type u) [Field K]

noncomputable def reverseBasis (s : ℕ) : Basis (ReverseAxes s) K (((Ax s → K)×K)×K) :=
  ((Pi.basisFun K (Ax s)).prod (Basis.singleton (Fin 1) K)).prod (Basis.singleton (Fin 1) K)

def xyPair {s : ℕ} (i : Fin s) : Set (ReverseAxes s) :=
  (oldAxis '' (pairAxes i : Set (Ax s))) ∪ {axisY s}

def reverseCubicSupports (s : ℕ) : Set (powersetCard (ReverseAxes s) 3) :=
  {T | axisZ s ∈ T.val ∨ ∃ i : Fin s, (T.val : Set (ReverseAxes s)) = xyPair i}

set_option linter.style.haveILetI false in
/-- Coordinate support of the union of the last-axis filtration and the pair cubes. -/
theorem reverse_supports_eq (s : ℕ) :
    {T : powersetCard (ReverseAxes s) 3 | 1 ≤ supportCount T.val {axisZ s}} ∪
      (⋃ i : Fin s, {T | (T.val : Set (ReverseAxes s)) ⊆ xyPair i ∪ {axisZ s}}) =
      reverseCubicSupports s := by
  ext T
  simp only [Set.mem_union,Set.mem_iUnion,Set.mem_ofPred_eq,reverseCubicSupports]
  have hsingle : 1 ≤ supportCount T.val {axisZ s} ↔ axisZ s ∈ T.val := by
    letI : DecidablePred (fun x : ReverseAxes s => x ∈ ({axisZ s} : Set (ReverseAxes s))) :=
      Classical.decPred _
    unfold supportCount
    rw [Nat.succ_le_iff,Finset.card_pos]
    constructor
    · rintro ⟨x,hx⟩
      have hx' := Finset.mem_filter.mp hx
      have h := Set.mem_singleton_iff.mp hx'.2
      exact h ▸ hx'.1
    · intro hx
      exact ⟨axisZ s,Finset.mem_filter.mpr ⟨hx,Set.mem_singleton _⟩⟩
  rw [hsingle]
  by_cases hno : axisZ s ∈ T.val
  · simp [hno]
  simp only [hno,false_or]
  refine exists_congr fun i => ?_
  have hcard : ((pairAxes i).map ⟨oldAxis,fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩).card = 2 := by simp
  let F : Finset (ReverseAxes s) :=
    insert (axisY s) ((pairAxes i).map ⟨oldAxis,fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩)
  have hF : (F : Set (ReverseAxes s)) = xyPair i := by
    ext t
    simp [F,xyPair]
    rfl
  have hfcard : F.card = 3 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem]
    · omega
    · intro hy
      rcases Finset.mem_map.mp hy with ⟨x,_,hx⟩
      have h : oldAxis x = axisY s := hx
      change (Sum.inl (Sum.inl x) : ReverseAxes s) = Sum.inl (Sum.inr (0 : Fin 1)) at h
      cases h
  rw [← hF]
  constructor
  · intro h
    have hTF : T.val ⊆ F := by
      intro x hx
      rcases h hx with hx'|hx'
      · exact hx'
      · exact (hno ((Set.mem_singleton_iff.mp hx') ▸ hx)).elim
    have hel := Finset.eq_of_subset_of_card_le hTF (by rw [hfcard,Set.powersetCard.card_eq])
    rw [hel]
  · intro h
    exact h ▸ Set.subset_union_left


/-- Coordinate expression for the reverse support when the last-axis and
pair annihilators have been put in the chosen ordered dual basis. -/
theorem reverse_coordinate_of_annihilators
    {V : Type u} [AddCommGroup V] [Module K V] {s : ℕ}
    (b : Basis (ReverseAxes s) K V) :
    degreeFiltration (coordinateSpan b {axisZ s}) 3 1 ⊔
      (⨆ i : Fin s, powerPiece (coordinateSpan b (xyPair i ∪ {axisZ s})) 3) =
      coordinateSpan (b.exteriorPower 3) (reverseCubicSupports s) := by
  rw [degreeFiltration_coordinateSpan]
  simp only [powerPiece_coordinateSpan]
  rw [coordinateSpan_iSup]
  simp only [coordinateSpan,← Submodule.span_union,← Set.image_union]
  rw [reverse_supports_eq]
private theorem coordinateSpan_prod_axes
    {K V W I J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (b : Basis I K V) (c : Basis J K W) (A : Set I) (B : Set J) :
    coordinateSpan (b.prod c) ((Sum.inl '' A) ∪ (Sum.inr '' B)) =
      (coordinateSpan b A).prod (coordinateSpan c B) := by
  rw [LinearMap.prod_eq_sup_map]
  simp only [coordinateSpan, Set.image_union, Submodule.span_union, Submodule.map_span,
    Set.image_image]
  have hL : (fun i => (b.prod c) (Sum.inl i)) = fun i => LinearMap.inl K V W (b i) :=
    funext fun i => Basis.prod_apply b c (Sum.inl i)
  have hR : (fun i => (b.prod c) (Sum.inr i)) = fun i => LinearMap.inr K V W (c i) :=
    funext fun i => Basis.prod_apply b c (Sum.inr i)
  rw [hL,hR]

private theorem reverse_ann_axes {s : ℕ} (i : Fin s) :
    (Sum.inl '' (Sum.inl '' ((pairAxes i : Set (Ax s))ᶜ)) : Set (ReverseAxes s))ᶜ =
      xyPair i ∪ {axisZ s} := by
  apply Set.ext
  rintro ((x|y)|z)
  · simp [xyPair,oldAxis,axisY,axisZ]
  · have hy : y = 0 := Subsingleton.elim _ _
    subst y
    simp [xyPair,oldAxis,axisY,axisZ]
  · have hz : z = 0 := Subsingleton.elim _ _
    subst z
    simp [xyPair,oldAxis,axisY,axisZ]

private theorem coordinate_ann {V : Type u} [AddCommGroup V] [Module K V]
    {A : Type} [LinearOrder A] [Fintype A] (b : Basis A K V) {U : Submodule K V} {J L : Set A}
    (h : U = coordinateSpan b J) (hh : Jᶜ = L) :
    U.dualAnnihilator = coordinateSpan b.dualBasis L := by
  rw [h,coordinateSpan_dualAnnihilator,hh]

private theorem reverse_dual_plane {s : ℕ} (i : Fin s) :
    (((reversePlanes K i).map (LinearMap.inl K (Ax s → K) K)).map
      (LinearMap.inl K ((Ax s → K)×K) K)).dualAnnihilator =
      coordinateSpan (reverseBasis K s).dualBasis (xyPair i ∪ {axisZ s}) := by
  let J : Set (ReverseAxes s) := Sum.inl '' (Sum.inl '' ((pairAxes i : Set (Ax s))ᶜ))
  have hp : ((reversePlanes K i).map (LinearMap.inl K (Ax s → K) K)).map
      (LinearMap.inl K ((Ax s → K)×K) K) = coordinateSpan (reverseBasis K s) J := by
    have hi {A B : Type u} [AddCommGroup A] [Module K A]
        [AddCommGroup B] [Module K B] (U : Submodule K A) :
        U.map (LinearMap.inl K A B) = U.prod ⊥ := by
      rw [LinearMap.prod_eq_sup_map,Submodule.map_bot,sup_bot_eq]
    rw [hi (A := (Ax s → K)×K) (B := K),hi (A := Ax s → K) (B := K)]
    simp only [reversePlanes]
    have h1 : J = Sum.inl '' (Sum.inl '' ((pairAxes i : Set (Ax s))ᶜ) ∪
        (Sum.inr '' (∅ : Set (Fin 1)))) ∪ (Sum.inr '' (∅ : Set (Fin 1))) := by simp [J]
    dsimp only [reverseBasis]
    rw [h1,coordinateSpan_prod_axes,coordinateSpan_prod_axes]
    simp [coordinateSpan]
  have hJ : Jᶜ = xyPair i ∪ {axisZ s} := reverse_ann_axes i
  exact coordinate_ann K (reverseBasis K s) hp hJ

set_option maxHeartbeats 350000 in
/-- The last dual axis and the remaining complete pairs with the middle
axis give the exact monomial support of the dual reverse enhancement. -/
theorem reverse_cubic_coordinate [CharZero K] {s : ℕ} (hs : 2 ≤ s)
    (vol : (⋀[K]^(finrank K (((Ax s → K)×K)×K)) (((Ax s → K)×K)×K)) ≃ₗ[K] K)
    (hd : (s*2-3+2)+3 = finrank K (((Ax s → K)×K)×K)) :
    let E := ((PairFamily.reverse (K := K) hs).enhancement
      (reverseDirections (n := 2) (by decide))).map
        (exteriorPower.map (s*2-3+2) (splitTwo (K := K) (H := Ax s → K)).toLinearMap)
    E.map (complementDuality vol hd).toLinearMap =
      coordinateSpan ((reverseBasis K s).dualBasis.exteriorPower 3) (reverseCubicSupports s) := by
  dsimp only
  rw [Reverse.reverse_cubic_dual hs vol hd]
  let Z := LinearMap.inl K ((Ax s → K)×K) K
  let b := reverseBasis K s
  have hz : Z.range = coordinateSpan b (Set.range Sum.inl) := by
    rw [show Set.range (Sum.inl : (Ax s ⊕ Fin 1) → ReverseAxes s) =
      (Sum.inl '' (Set.univ : Set (Ax s ⊕ Fin 1))) ∪
      (Sum.inr '' (∅ : Set (Fin 1))) by simp]
    dsimp only [b,reverseBasis]
    rw [coordinateSpan_prod_axes]
    rw [show coordinateSpan _ (Set.univ : Set (Ax s ⊕ Fin 1)) = ⊤ by
      rw [coordinateSpan,Set.image_univ,Basis.span_eq],
      show coordinateSpan _ (∅ : Set (Fin 1)) = ⊥ by simp [coordinateSpan]]
    exact (Submodule.map_top _).symm.trans (Submodule.map_inl _ )
  have hAnn (i : Fin s) :
      (((reverseTuple K hs).addComplement.planes i).map Z).dualAnnihilator =
      coordinateSpan b.dualBasis (xyPair i ∪ {axisZ s}) := by
    have hh := reverse_dual_plane K i
    change ((((reverseTuple K hs).planes i).map (LinearMap.inl K (Ax s → K) K)).map
      (LinearMap.inl K ((Ax s → K)×K) K)).dualAnnihilator = _
    rw [reverseTuple_planes]
    exact hh
  change degreeFiltration Z.range.dualAnnihilator 3 1 ⊔
      (⨆ i, powerPiece (((reverseTuple K hs).addComplement.planes i).map Z).dualAnnihilator 3) = _

  have he : (Set.range (Sum.inl : (Ax s ⊕ Fin 1) → ReverseAxes s))ᶜ = {axisZ s} := by
    apply Set.ext
    rintro (t|t)
    · simp [axisZ]
    · have ht : t = 0 := Subsingleton.elim _ _
      subst t
      simp [axisZ]
  have hZ : Z.range.dualAnnihilator = coordinateSpan b.dualBasis {axisZ s} := by
    exact coordinate_ann K b hz he
  rw [hZ,iSup_congr (fun i => congrArg (fun U => powerPiece U 3) (hAnn i))]
  exact reverse_coordinate_of_annihilators K b.dualBasis

end
end BDD.GeneralDegree.CubicAlternative
