module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicGeometry
public import BDdGLeanFormalization.Rank.ExteriorSigns
import Mathlib.Tactic

/-! # Literal sign orbits in the nested graph registry -/

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open RankCertificate Set

variable {K : Type*} [Field K] {d q h : Nat}

def activeBits (g : Fin (2^d)) : Finset (Fin d) :=
  Finset.univ.filter fun i => g.val.testBit i.val

theorem activeBits_bijective (d : Nat) :
    Function.Bijective (activeBits (d := d)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro g h eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i < d
  · have := congrArg (fun s : Finset (Fin d) => (⟨i,small⟩ : Fin d) ∈ s) eq
    simpa [activeBits] using this
  · have high (x : Fin (2^d)) : x.val.testBit i = false :=
      Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [high,high]

private theorem count_product (g w d : Nat) :
    (-1 : K)^((List.range d).countP fun b => g.testBit b && w.testBit b) =
      ∏ b : Fin d, if g.testBit b.val then (if w.testBit b.val then (-1 : K) else 1) else 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.countP_append, pow_add, ih, Fin.prod_univ_castSucc]
    cases hg : g.testBit d <;> cases hw : w.testBit d <;> simp [hg,hw]

/-- The archive counts only through the highest active bit. Higher positions
in the fixed-width group representation contribute the identity. -/
theorem diagonalSign_cast (g : Fin (2^d)) (w : Nat) :
    (diagonalSign g.val w : K) =
      ∏ b ∈ activeBits g, if w.testBit b.val then (-1 : K) else 1 := by
  unfold diagonalSign activeBits
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.prod_filter, ← count_product]
  have extend (m n : Nat) (le : m ≤ n) (high : ∀ b ≥ m, (g.val.testBit b && w.testBit b) = false) :
      (List.range n).countP (fun b => g.val.testBit b && w.testBit b) =
      (List.range m).countP (fun b => g.val.testBit b && w.testBit b) := by
    induction n, le using Nat.le_induction with
    | base => rfl
    | succ n hn ih => simp [List.range_succ, List.countP_append, ih, high n hn]
  rcases le_total (w.log2+1) d with le|le
  · rw [extend _ _ le (fun b hb => by
      have h := Nat.testBit_lt_two_pow (Nat.lt_log2_self (n := w) |>.trans_le
        (Nat.pow_le_pow_right (by decide) hb))
      simp [h])]
  · rw [extend _ _ le (fun b hb => by
      have h := Nat.testBit_lt_two_pow (g.isLt.trans_le (Nat.pow_le_pow_right (by decide) hb))
      simp [h])]

def signWeights (n d : Nat) (weights : Array Nat) (j : Fin n) (b : Fin d) : Bool :=
  weights[j.val]!.testBit b.val

theorem signScalar_exterior {ι β : Type*} [LinearOrder ι] {k : Nat}
    (w : ι → β → Bool) (g : Finset β) (s : powersetCard ι k) :
    (∏ j : Fin k, signScalar (K := K) w g (powersetCard.ofFinEmbEquiv.symm s j)) =
      signScalar (exteriorWeight w) g s := by
  unfold signScalar
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro t _
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one,
    neg_one_pow_eq_pow_mod_two]
  unfold exteriorWeight
  let n := (Finset.univ.filter (fun j : Fin k => w (powersetCard.ofFinEmbEquiv.symm s j) t)).card
  change (-1 : K) ^ (n % 2) = if decide (n % 2 = 1) then -1 else 1
  rcases Nat.mod_two_eq_zero_or_one n with hn|hn <;> simp [hn]

/-- Rescaling the rows of the graph chart changes each column by a unit.
Thus the literal orbit and the sign action generate exactly the same space. -/
theorem span_signGraph_orbit (w : Fin (q+1+h) → Fin d → Bool)
    (f : Frame K (Fin (q+1+h)) q) :
    Submodule.span K (range (fun a : Fin (2^d) × GraphColumn q h =>
      graphColumnVector (diagonalGraph (q := q) (signScalar w (activeBits a.1)) f) a.2)) =
      orbitSpan (exteriorWeight w) Finset.univ (graphColumnVector (h := h) f) := by
  let D (g : Fin (2^d)) := signScalar (K := K) w (activeBits g)
  have nz (g i) : D g i ≠ 0 := left_ne_zero_of_mul_eq_one (signScalar_sq w (activeBits g) i)
  let scale (g : Fin (2^d)) (c : GraphColumn q h) := ∏ i, graphRowScalars (D g) c i
  have unit (g c) : scale g c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => graphRowScalars_ne_zero _ (nz g) c i
  have eq (g : Fin (2^d)) (c : GraphColumn q h) :
      graphColumnVector (diagonalGraph (q := q) (D g) f) c =
        scale g c • signAction (exteriorWeight w) (activeBits g) (graphColumnVector f c) := by
    funext s
    rw [graphColumnVector_diagonal _ (nz g)]
    unfold D
    rw [signScalar_exterior, mul_assoc]
    rfl
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,c⟩,rfl⟩
    change graphColumnVector (diagonalGraph (q := q) (D g) f) c ∈ orbitSpan _ _ _
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Finset.subset_univ _, c, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨bits,_,c,rfl⟩
    obtain ⟨g,rfl⟩ := (activeBits_bijective d).surjective bits
    rw [← inv_smul_smul₀ (unit g c) (signAction _ _ _), ← eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(g,c),rfl⟩)

def nestedFrame (K : Type*) [Field K] (q h : Nat) (weights : Array Nat)
    (seeds : List SignSeed) (t : Nat) : Frame K (Fin (q+1+h)) q :=
  fun i j => ((Encoding.nested weights seeds).entry t i.val j.val : K)

def seedFrame (K : Type*) [Field K] (q h : Nat) (seed : SignSeed) :
    Frame K (Fin (q+1+h)) q := fun i j => (seed.rows[i.val]!)[j.val]!

def nestedSpan (K : Type*) [Field K] (q h : Nat) (weights : Array Nat)
    (seeds : List SignSeed) (r : Nat) :=
  Submodule.span K (range (fun a : Fin r × GraphColumn q h =>
    graphColumnVector (nestedFrame K q h weights seeds a.1.val) a.2))

theorem nestedFrame_head (weights : Array Nat) (seed : SignSeed) (rest : List SignSeed)
    (group : seed.group = 2^d) (g : Fin (2^d)) :
    nestedFrame K q h weights (seed :: rest) g.val =
      diagonalGraph (q := q) (signScalar (signWeights (q+1+h) d weights) (activeBits g))
        (seedFrame K q h seed) := by
  funext i j
  have lt : g.val < seed.group := group.symm ▸ g.isLt
  have inv (a : Fin (q+1+h)) :
      (signScalar (K := K) (signWeights (q+1+h) d weights) (activeBits g) a)⁻¹ =
        signScalar (signWeights (q+1+h) d weights) (activeBits g) a :=
    inv_eq_of_mul_eq_one_right (signScalar_sq _ _ _)
  simp only [nestedFrame, Encoding.entry, signPoint, ite_eq_left lt, Int.cast_mul,
    Int.cast_natCast, diagonalSign_cast g, diagonalGraph, inv]
  rfl

theorem nestedFrame_tail (weights : Array Nat) (seed : SignSeed) (rest : List SignSeed)
    (t : Nat) :
    nestedFrame K q h weights (seed :: rest) (seed.group+t) =
      nestedFrame K q h weights rest t := by
  funext i j
  simp [nestedFrame, Encoding.entry, signPoint]

/-- Peeling one complete seed is valid at every later prefix, independently
of the sizes of the following subgroups. -/
theorem nestedSpan_cons (weights : Array Nat) (seed : SignSeed) (rest : List SignSeed)
    (group : seed.group = 2^d) (r : Nat) :
    nestedSpan K q h weights (seed :: rest) (seed.group+r) =
      orbitSpan (exteriorWeight (signWeights (q+1+h) d weights)) Finset.univ
        (graphColumnVector (seedFrame K q h seed)) ⊔ nestedSpan K q h weights rest r := by
  rw [← span_signGraph_orbit]
  unfold nestedSpan
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨t,c⟩,rfl⟩
    by_cases small : t.val < seed.group
    · left
      let g : Fin (2^d) := ⟨t.val, by omega⟩
      exact ⟨(g,c), congrArg (fun f => graphColumnVector f c)
        (nestedFrame_head weights seed rest group g).symm⟩
    · right
      refine ⟨(⟨t.val-seed.group, by omega⟩,c), ?_⟩
      dsimp only
      rw [← nestedFrame_tail weights seed rest, Nat.add_sub_of_le (by omega : seed.group ≤ t.val)]
  · rintro (⟨⟨g,c⟩,rfl⟩|⟨⟨t,c⟩,rfl⟩)
    · exact ⟨(⟨g.val, by omega⟩,c), congrArg (fun f => graphColumnVector f c)
        (nestedFrame_head weights seed rest group g)⟩
    · exact ⟨(⟨seed.group+t.val, by omega⟩,c), congrArg (fun f => graphColumnVector f c)
        (nestedFrame_tail weights seed rest t.val)⟩

theorem nested_matrix_rank (s : Spec) (weights : Array Nat) (seeds : List SignSeed)
    (encoded : s.frames = .nested weights seeds) :
    (s.matrix.map (Int.castRingHom K)).rank =
      Module.finrank K (nestedSpan K s.predDegree s.height weights seeds s.order) := by
  rw [Spec.matrix, graphMatrix_map, Matrix.rank_eq_finrank_span_cols]
  unfold Spec.frame
  rw [encoded]
  rfl

end
end BDD.GeneralDegree.ArchivedMatrices
