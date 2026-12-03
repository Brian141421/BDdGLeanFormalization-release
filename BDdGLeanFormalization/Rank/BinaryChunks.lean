module

public import BDdGLeanFormalization.Rank.PackedBinary

/-! # Composable packed elimination
State payloads are ordinary Lean lists. Chunk boundaries compare their exact
contents, and proofs can compose without reducing a previously checked chunk.
-/

namespace RankCertificate

@[expose] public section

/-- Process a prefix of the remaining columns, retaining their quotient coordinates. -/
def binaryChunk (n : ℕ) : ℕ → List ℕ → ℕ × List ℕ
  | 0, xs => (0, xs)
  | _+1, [] => (0, [])
  | fuel+1, a :: xs =>
    match (List.finRange n).find? (fun i => a.testBit i.val) with
    | none => binaryChunk n fuel xs
    | some i =>
      let result := binaryChunk n fuel (xs.map fun b => if b.testBit i.val then b ^^^ a else b)
      (1 + result.1, result.2)

theorem binaryChunk_length (n s : ℕ) (xs : List ℕ) :
    (binaryChunk n s xs).2.length = xs.length - s := by
  induction s generalizing xs with
  | zero => simp [binaryChunk]
  | succ s ih =>
    cases xs with
    | nil => simp [binaryChunk]
    | cons a xs =>
      rw [binaryChunk]
      split <;> simp [ih]

/-- The pivot counts of successive chunks add. The final kernel proof can
reuse checked transition equalities independently of the producer. -/
theorem binaryRankAux_chunk (n s t : ℕ) (xs : List ℕ) :
    binaryRankAux n (s+t) xs =
      (binaryChunk n s xs).1 + binaryRankAux n t (binaryChunk n s xs).2 := by
  induction s generalizing xs with
  | zero => simp [binaryChunk]
  | succ s ih =>
    cases xs with
    | nil => rw [binaryChunk, Nat.succ_add, binaryRankAux]; cases t <;> rfl
    | cons a xs =>
      rw [binaryChunk, Nat.succ_add, binaryRankAux]
      cases h : (List.finRange n).find? (fun i => a.testBit i.val) <;>
        simp [ih, Nat.add_assoc]

/-- A checked chunk adds its pivots to the rank of the exact residual list. -/
theorem binaryRankAux_of_transition (n s t : ℕ) {xs ys : List ℕ} {r : ℕ}
    (h : binaryChunk n s xs = (r, ys)) :
    binaryRankAux n (s+t) xs = r + binaryRankAux n t ys := by
  rw [binaryRankAux_chunk, h]

theorem columnSpan_decoded_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {xs : List ℕ} (hlen : xs.length = n)
    (h : ∀ (i : Fin m) (j : Fin n), decodeBinary m (xs[j.val]'(by simp [hlen])) i =
      (A i j : ZMod 2)) :
    columnSpan (xs.map (decodeBinary m)) =
      Submodule.span (ZMod 2) (Set.range (A.map (Int.castRingHom (ZMod 2))).col) := by
  rw [columnSpan]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := List.mem_map.mp hy
    obtain ⟨j,hj,hej⟩ := List.mem_iff_getElem.mp hx
    refine ⟨⟨j,hlen ▸ hj⟩, ?_⟩
    have hcol : decodeBinary m (xs[j]'hj) = (A.map (Int.castRingHom (ZMod 2))).col ⟨j,hlen ▸ hj⟩ := by
      funext i
      exact h i ⟨j,hlen ▸ hj⟩
    rw [hej] at hcol
    exact hcol.symm.trans hxy
  · rintro ⟨j,rfl⟩
    have hj : j.val < xs.length := by simp [hlen]
    apply List.mem_map.mpr
    refine ⟨xs[j.val], List.mem_iff_getElem.mpr ⟨j.val,hj,rfl⟩, ?_⟩
    funext i
    exact h i j

/-- Transfer a packed certificate, checked in any number of chunks, to the
signed integer matrix over a characteristic-zero field. -/
theorem rank_ge_of_binaryRankAux {K : Type*} [Field K] [CharZero K] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (xs : List ℕ) (hlen : xs.length = n)
    (h : ∀ (i : Fin m) (j : Fin n), decodeBinary m (xs[j.val]'(by simp [hlen])) i =
      (A i j : ZMod 2))
    (hr : r ≤ binaryRankAux m n xs) :
    r ≤ (A.map (Int.castRingHom K)).rank := by
  have haux := (eliminateAux_sound (K := ZMod 2) (List.finRange m) (fun _ => by simp) n
    (xs.map (decodeBinary m)) (by simp [hlen])).rank_eq
  rw [← binaryRankAux_refines, columnSpan_decoded_eq hlen h, ← Matrix.rank_eq_finrank_span_cols] at haux
  exact (hr.trans_eq haux).trans (rank_zmod_le_charZero A 2)

end

end RankCertificate
