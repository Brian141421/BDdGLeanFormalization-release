module

public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicAssembly
public import BDdGLeanFormalization.Rank.NumericalReplay.PrimeSound
import Mathlib.Tactic

namespace BDD.NumericalReplay

@[expose] public section

variable {p a b : Nat}

theorem canonical_append {x y : Dense} (hx : Canonical p a x) (hy : Canonical p b y) :
    Canonical p (a+b) (x ++ y) ∧
    decodePrime p (a+b) (x ++ y) = Fin.append (decodePrime p a x) (decodePrime p b y) := by
  obtain ⟨rfl,hx⟩ := hx
  obtain ⟨rfl,hy⟩ := hy
  constructor
  · refine ⟨by simp, fun j hj => ?_⟩
    rw [getElem!_pos _ _ (by simpa using hj)]
    by_cases h : j < x.size
    · rw [Array.getElem_append_left h]
      simpa [getElem!_pos, h] using hx j h
    · rw [Array.getElem_append_right (by omega)]
      have lt : j-x.size < y.size := by omega
      simpa [getElem!_pos, lt] using hy _ lt
  · funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      simp only [decodePrime, Fin.val_castAdd]
      rw [getElem!_pos (x ++ y) j.val (by simp; omega), Array.getElem_append_left j.isLt,
        getElem!_pos x j.val j.isLt]
    · intro j
      rw [Fin.append_right]
      simp [decodePrime, getElem!_pos, j.isLt]

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def appendLinear (f : V →ₗ[ZMod p] (Fin a → ZMod p))
    (g : V →ₗ[ZMod p] (Fin b → ZMod p)) : V →ₗ[ZMod p] (Fin (a+b) → ZMod p) where
  toFun x := Fin.append (f x) (g x)
  map_add' x y := by
    funext j
    refine Fin.addCases ?_ ?_ j <;> intro i <;> simp
  map_smul' c x := by
    funext j
    refine Fin.addCases ?_ ?_ j <;> intro i <;> simp

theorem joinChunks_rank (count : Nat) (piece : Nat → QuotientChunk) (m : Nat) :
    (joinChunks count piece m).rank = ∑ i : Fin m, (piece i.val).rank := by
  induction m with
  | zero => simp [joinChunks]
  | succ m ih => rw [Fin.sum_univ_castSucc, joinChunks]; exact congrArg (· + (piece m).rank) ih

/-- All columns share the same linear flattening, including when some
characters contribute no coordinates. -/
theorem joinChunks_decode {count m : Nat} (piece : Nat → QuotientChunk)
    (v : Fin count → V)
    (parts : ∀ i : Fin m, ∃ f : V →ₗ[ZMod p] (Fin (piece i.val).width → ZMod p),
      ∀ j : Fin count, Canonical p (piece i.val).width ((piece i.val).column j.val) ∧
        decodePrime p (piece i.val).width ((piece i.val).column j.val) = f (v j)) :
    let t := joinChunks count piece m
    ∃ F : V →ₗ[ZMod p] (Fin t.width → ZMod p), ∀ j : Fin count,
      Canonical p t.width t.columns[j.val]! ∧
      decodePrime p t.width t.columns[j.val]! = F (v j) := by
  induction m with
  | zero =>
    refine ⟨0, fun j => ?_⟩
    simp [joinChunks, Canonical, getElem!_pos, j.isLt, funext_iff]
  | succ m ih =>
    obtain ⟨f,hf⟩ := ih (fun i => parts i.castSucc)
    obtain ⟨g,hg⟩ := parts (Fin.last m)
    refine ⟨appendLinear f g, fun j => ?_⟩
    simp only [joinChunks]
    rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]
    obtain ⟨can,eq⟩ := canonical_append (hf j).1 (hg j).1
    rw [(hf j).2, (hg j).2] at eq
    exact ⟨can,eq⟩

theorem insertSlice_add (cols : Array Dense) (start a b : Nat) (s : PrimeState) :
    insertSlice cols start (a+b) s =
      insertSlice cols (start+a) b (insertSlice cols start a s) := by
  induction a generalizing start s with
  | zero => simp [insertSlice]
  | succ a ih =>
    rw [Nat.succ_add, insertSlice, ih, insertSlice]
    rw [show start+1+a = start+(a+1) by omega]

variable [Fact p.Prime]

theorem insertSlice_sound {n : Nat} {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S)
    (cols : Array Dense) (start fuel : Nat)
    (valid : ∀ i, start ≤ i → i < start+fuel →
      Canonical p n cols[i]! ∧ decodePrime p n cols[i]! ∈ S) :
    (insertSlice cols start fuel s).SoundAt S := by
  induction fuel generalizing start s with
  | zero => exact hs
  | succ fuel ih =>
    obtain ⟨can,mem⟩ := valid start le_rfl (by omega)
    rw [insertSlice]
    exact ih (PrimeState.insert_sound hs _ can mem) _ (fun i lo hi => valid i (by omega) (by omega))

/-- Elimination on a prefix of flattened columns cannot exceed the
dimension of the original quotient subspace containing that prefix. -/
theorem joinChunks_rank_le {count m limit : Nat} (piece : Nat → QuotientChunk)
    (v : Fin count → V) (S : Submodule (ZMod p) V) [Module.Finite (ZMod p) S]
    (hp : p < 2^32) (hl : limit ≤ count)
    (members : ∀ j : Fin count, j.val < limit → v j ∈ S)
    (parts : ∀ i : Fin m, ∃ f : V →ₗ[ZMod p] (Fin (piece i.val).width → ZMod p),
      ∀ j : Fin count, Canonical p (piece i.val).width ((piece i.val).column j.val) ∧
        decodePrime p (piece i.val).width ((piece i.val).column j.val) = f (v j)) :
    (joinChunks count piece m).prefixRank p limit ≤ Module.finrank (ZMod p) S := by
  obtain ⟨F,hF⟩ := joinChunks_decode piece v parts
  refine le_trans ?_ (Submodule.finrank_map_le F S)
  apply PrimeState.SoundAt.rank_le
  apply insertSlice_sound (PrimeState.empty_soundAt _ hp)
  intro i _ hi
  let j : Fin count := ⟨i, by omega⟩
  exact ⟨(hF j).1, v j, members j (by simp [j]; omega), (hF j).2.symm⟩

end
end BDD.NumericalReplay
