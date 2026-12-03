module

public import BDdGLeanFormalization.GeneralDegree.Replay
public import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! # Sufficient criteria for the original sorted rectangular checker -/

namespace BDD.GeneralDegree.UniformRoot

@[expose] public section

def pieceTotal (pieces : List (ℕ × ℕ)) : ℕ :=
  (pieces.map (fun x => x.1*x.2)).sum

theorem pieceTotal_filter_zero (pieces : List (ℕ × ℕ)) :
    pieceTotal (pieces.filter (fun x => x.1 != 0)) = pieceTotal pieces := by
  induction pieces with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    by_cases ha : a = 0 <;> simp [pieceTotal,ha] at ih ⊢ <;> omega

private theorem prefixMargins_of_total {n u start : ℕ} (pieces : List (ℕ × ℕ))
    (hs : ∀ p ∈ pieces, p.2 ≤ u)
    (h : start + pieceTotal pieces + u*(u-1) < n) :
    prefixMargins n u start pieces = true := by
  induction pieces generalizing start with
  | nil => rfl
  | cons p ps ih =>
    have hu := hs p (by simp)
    have hm := Nat.mul_le_mul_left u (show p.2-1 ≤ u-1 by omega)
    have h' : ∀ p ∈ ps, p.2 ≤ u := fun p hp => hs p (List.mem_cons_of_mem _ hp)
    simp only [pieceTotal,List.map_cons,List.sum_cons] at h
    simp only [prefixMargins,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by omega,ih h' ?_⟩
    unfold pieceTotal
    omega

theorem prefixMargins_mono {n u v start : ℕ} (pieces : List (ℕ × ℕ)) (hu : u ≤ v)
    (h : prefixMargins n v start pieces = true) : prefixMargins n u start pieces = true := by
  induction pieces generalizing start with
  | nil => rfl
  | cons p ps ih =>
    simp only [prefixMargins,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _).trans_lt h.1,ih h.2⟩

theorem prefixMargins_filter_zero {n u start : ℕ} (pieces : List (ℕ × ℕ))
    (h : prefixMargins n u start pieces = true) :
    prefixMargins n u start (pieces.filter (fun x => x.1 != 0)) = true := by
  induction pieces generalizing start with
  | nil => rfl
  | cons p ps ih =>
    simp only [prefixMargins,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hp : p.1 = 0
    · exact (by simpa [hp] using ih (by simpa [hp] using h.2))
    · simpa [hp,prefixMargins,h.1] using ih h.2

private theorem largest_le {pieces : List (ℕ × ℕ)} {u : ℕ}
    (hu : ∀ p ∈ pieces, p.2 ≤ u) : (pieces.head?.map Prod.snd).getD 0 ≤ u := by
  cases pieces with
  | nil => simp
  | cons p ps => exact hu p (by simp)

theorem rect_of_total {s : RightSystem} {u : ℕ}
    (hp : ∀ p ∈ s.pieces, 0 < p.2) (hu : ∀ p ∈ s.pieces, p.2 ≤ u)
    (hb : (s.nominal : ℤ) = s.ambient+s.offset)
    (hm : pieceTotal s.pieces+u*(u-1) < s.ambient) : s.rect = true := by
  let f := s.pieces.filter (fun x => x.1 != 0)
  let p := f.insertionSort (fun x y => y.2 ≤ x.2)
  have hsort : p.Perm f := List.perm_insertionSort _ _
  have he : pieceTotal p = pieceTotal f :=
    (hsort.map (fun x : ℕ × ℕ => x.1*x.2)).sum_eq
  have ht : pieceTotal p = pieceTotal s.pieces := he.trans (pieceTotal_filter_zero _)
  have hp' : ∀ x ∈ p, x.2 ≤ u := fun x hx =>
    hu x (List.mem_of_mem_filter (hsort.mem_iff.mp hx))
  have hpre := prefixMargins_of_total (n := s.ambient) (start := 0) p hp'
    (by simpa [ht] using hm)
  unfold RightSystem.rect
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨fun x hx => by simpa using hp x hx,hb⟩,
    prefixMargins_mono p (largest_le hp') hpre⟩

theorem rect_of_sorted_prefixes {s : RightSystem} {u : ℕ} {pieces : List (ℕ × ℕ)}
    (hp : ∀ p ∈ s.pieces, 0 < p.2)
    (hb : (s.nominal : ℤ) = s.ambient+s.offset)
    (hperm : (s.pieces.filter (fun x => x.1 != 0)).Perm
      (pieces.filter (fun x => x.1 != 0)))
    (hs : pieces.Pairwise (fun x y => y.2 < x.2))
    (hu : ∀ p ∈ pieces, p.2 ≤ u) (hpre : prefixMargins s.ambient u 0 pieces = true) :
    s.rect = true := by
  let p := pieces.filter (fun x => x.1 != 0)
  have hpw : p.Pairwise (fun x y => y.2 ≤ x.2) := (hs.imp fun h => h.le).filter _
  have hstrict : p.Pairwise (fun x y => y.2 < x.2) := hs.filter _
  have hinj {a b : ℕ × ℕ} (ha : a ∈ p) (hb : b ∈ p) (he : a.2 = b.2) : a = b := by
    have hnd : (p.map Prod.snd).Nodup := List.nodup_iff_pairwise_ne.mpr
      ((List.pairwise_map.mpr hstrict).imp fun h => ne_of_gt h)
    exact (List.inj_on_of_nodup_map hnd) ha hb he
  let l := (s.pieces.filter (fun x => x.1 != 0)).insertionSort (fun x y => y.2 ≤ x.2)
  have hl : l.Perm p := (List.perm_insertionSort _ _).trans hperm
  have he : l = p := by
    refine List.Perm.eq_of_pairwise ?_ (List.pairwise_insertionSort _ _) hpw hl
    exact fun a b ha hb hab hba => hinj (hl.mem_iff.mp ha) hb (Nat.le_antisymm hba hab)
  change ((s.pieces.all (fun x => decide (0 < x.2)) &&
    decide ((s.nominal : ℤ) = s.ambient+s.offset)) &&
    prefixMargins s.ambient ((l.head?.map Prod.snd).getD 0) 0 l) = true
  rw [he]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨fun x hx => by simpa using hp x hx,hb⟩,
    prefixMargins_mono p (largest_le (fun x hx => hu x (List.mem_of_mem_filter hx)))
      (prefixMargins_filter_zero _ hpre)⟩

end
end BDD.GeneralDegree.UniformRoot
