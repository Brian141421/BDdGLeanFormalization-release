module

public import BDdGLeanFormalization.GeneralDegree.Replay
public import BDdGLeanFormalization.Stationarity
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! # From the checked numerical margins to polynomial-family ranks -/

open Module PolynomialRank

namespace BDD.GeneralDegree

@[expose] public section

variable {K I σ m c G : Type*} [Field K] [Infinite K] [Fintype I] [DecidableEq I]
  [Fintype m] [Fintype c] (F : Families K I σ m c)

/-- Multiplicities of a labelled list. Repeated labels add their counts. -/
def rightMultiplicity (pieces : List (I × ℕ)) : I → ℕ :=
  (pieces.map fun (i,n) => Pi.single i n).sum

omit [Fintype I] in
private theorem rightMultiplicity_perm {pieces other : List (I × ℕ)} (h : pieces.Perm other) :
    rightMultiplicity pieces = rightMultiplicity other :=
  (h.map _).sum_eq

omit [Fintype I] in
private theorem rightMultiplicity_filter (pieces : List (I × ℕ)) :
    rightMultiplicity (pieces.filter (fun x => x.2 != 0)) = rightMultiplicity pieces := by
  induction pieces with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using hx)]
      simpa [rightMultiplicity, hx] using ih
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      exact congrArg (Pi.single x.1 x.2 + ·) ih

private theorem prefix_extension (ρ : G → (m → K) ≃ₗ[K] (m → K))
    (stable : F.StableImages ρ) {N P : ℕ} (detect : ∀ i, F.Detects ρ i N)
    {J : Set I} (hP : ∀ i ∈ J, F.dim i ≤ P)
    (pieces : List (I × ℕ))
    (active : ∀ x ∈ pieces, x.1 ∈ J ∧ 0 < x.2 ∧ 0 < F.dim x.1)
    (d : I → ℕ) (hd : ∀ i, 0 < d i → i ∈ J) (R : ℕ) (hR : R ≤ F.rank d)
    (hcut : prefixMargins N P R (pieces.map fun (i,n) => (n,F.dim i)) = true) :
    R + (pieces.map fun (i,n) => n*F.dim i).sum ≤ F.rank (d + rightMultiplicity pieces) := by
  induction pieces generalizing d R with
  | nil => simpa [rightMultiplicity] using hR
  | cons x xs ih =>
    obtain ⟨hj,ht,hp⟩ := active x (List.mem_cons_self)
    let next := R + x.2 * F.dim x.1
    have he : decide (next + P*(F.dim x.1-1) < N) &&
        prefixMargins N P next (xs.map fun (i,n) => (n,F.dim i)) = true := hcut
    obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp he
    have hf : next ≤ F.rank (d + Pi.single x.1 x.2) :=
      F.certified_extension ρ stable x.1 (detect x.1) d J hj hp hd hP hR ht
        ((Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.sub_le x.2 1)) R) _).trans_lt (of_decide_eq_true hc))
    have hnext (i : I) (hi : 0 < ((d + Pi.single x.1 x.2 : I → ℕ) i)) : i ∈ J := by
      by_cases hh : i = x.1
      · exact hh ▸ hj
      · exact hd _ (by simpa [Pi.add_apply, Pi.single_eq_of_ne hh] using hi)
    have hr := ih (fun y hy => active y (List.mem_cons_of_mem x hy)) _
      hnext next hf hs
    simpa only [next, rightMultiplicity, List.map_cons, List.sum_cons, ← add_assoc] using hr

omit [Fintype I] [DecidableEq I] in
private theorem right_sum_filter (w : I → ℕ) (pieces : List (I × ℕ)) :
    ((pieces.filter (fun x => x.2 != 0)).map fun (i,n) => n*w i).sum =
      (pieces.map fun (i,n) => n*w i).sum := by
  induction pieces with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using hx)]
      simpa [hx] using ih
    · rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons, ih]

/-- The checker sorts only dimensions and counts. Lifting its sort to labelled
pieces preserves the multiplicities and works unchanged when dimensions tie. -/
theorem right_nonradial_rank_of_rect (ρ : G → (m → K) ≃ₗ[K] (m → K))
    (stable : F.StableImages ρ) {N radial : ℕ} {offset : ℤ}
    (detect : ∀ i, F.Detects ρ i N) (pieces : List (I × ℕ))
    (checked : (RightSystem.mk N (pieces.map fun (i,n) => (n,F.dim i)) radial offset).rect = true) :
    (pieces.map fun (i,n) => n*F.dim i).sum ≤ F.rank (rightMultiplicity pieces) := by
  let enc : I × ℕ → ℕ × ℕ := fun (i,n) => (n,F.dim i)
  let rel : (I × ℕ) → (I × ℕ) → Prop := fun x y => F.dim y.1 ≤ F.dim x.1
  let : DecidableRel rel := fun _ _ => Nat.decLe ..
  let : Std.Total rel := ⟨fun _ _ => le_total ..⟩
  let : IsTrans (I × ℕ) rel := ⟨fun _ _ _ a b => le_trans b a⟩
  let xs := pieces.filter (fun x => x.2 != 0)
  let ys := xs.insertionSort rel
  have hsort : ys.map enc =
      ((pieces.map enc).filter (fun x => x.1 != 0)).insertionSort (fun x y => y.2 ≤ x.2) := by
    unfold ys
    rw [List.map_insertionSort rel (fun x y : ℕ × ℕ => y.2 ≤ x.2) enc xs (fun _ _ _ _ => Iff.rfl)]
    rw [List.filter_map]
    rfl
  let P := ((ys.map enc).head?.map Prod.snd).getD 0
  let J : Set I := {i | ∃ x ∈ ys, x.1 = i}
  have hs := List.pairwise_insertionSort rel xs
  have hP : ∀ i ∈ J, F.dim i ≤ P := by
    rintro i ⟨x,hx,rfl⟩
    cases hy : ys with
    | nil => simp [hy] at hx
    | cons y l =>
      change ys.Pairwise rel at hs
      rw [hy, List.pairwise_cons] at hs
      rw [hy, List.mem_cons] at hx
      change F.dim x.1 ≤ ((ys.map enc).head?.map Prod.snd).getD 0
      rw [hy]
      rcases hx with rfl | hx
      · exact le_rfl
      · exact hs.1 _ hx
  have hp : ys.Perm xs := List.perm_insertionSort _ _
  have ha (x : I × ℕ) (hx : x ∈ ys) : x.1 ∈ J ∧ 0 < x.2 ∧ 0 < F.dim x.1 := by
    have hmem := List.mem_filter.mp (hp.mem_iff.mp hx)
    have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    have hpos := List.all_eq_true.mp this (enc x) (List.mem_map_of_mem hmem.1)
    exact ⟨⟨x,hx,rfl⟩, Nat.pos_of_ne_zero (by simpa using hmem.2), of_decide_eq_true hpos⟩
  have hc := (Bool.and_eq_true_iff.mp checked).2
  change prefixMargins N _ 0 _ = true at hc
  rw [← hsort] at hc
  have hres := prefix_extension F ρ stable detect hP ys ha 0 (by simp) 0 (Nat.zero_le _) hc
  have hsum : (xs.map fun (i,n) => n*F.dim i).sum = (pieces.map fun (i,n) => n*F.dim i).sum :=
    right_sum_filter F.dim pieces
  rw [zero_add, zero_add, (hp.map _).sum_eq, hsum, rightMultiplicity_perm hp,
    rightMultiplicity_filter] at hres
  exact hres

end
end BDD.GeneralDegree
