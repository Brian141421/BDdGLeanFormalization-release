module

public import BDdGLeanFormalization.Trivector.FrameRank
public import BDdGLeanFormalization.Trivector.SparseRank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Fin

/-! # Kernel-checked ranks at the elementary normal forms -/

open Set Set.powersetCard

namespace Trivector

@[expose] public section

/-- Fixed-width integer tables keep reduction of closed certificate entries small. -/
def packedEntry (payload width i : ℕ) : ℕ :=
  (payload >>> (width*i)) % 2^width

def packedSparse {m : ℕ} [NeZero m] (payload stride i : ℕ) : List (Fin m × ℤ) :=
  let row := packedEntry payload stride i
  (List.range (row % 32)).map fun j =>
    let entry := packedEntry (row >>> 5) 12 j
    let k := entry % 128
    let mag : ℤ := (entry / 128) % 16
    (⟨k % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩,
      if entry < 2048 then mag else -mag)

def bitFrame {r n : ℕ} (mask : Fin r → Fin 3 → ℕ) : Fin r → Frame ℤ (Fin n) :=
  fun p i j => if (mask p i).testBit j.val then 1 else 0

def rowDigits {n : ℕ} [NeZero n] (code : ℕ) (j : Fin 3) : Fin n :=
  ⟨(code / 10^(2-j.val) % 10) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

def unpackColumn {r n : ℕ} : Fin (r*(3*n)) ≃ Fin r × (Fin 3 × Fin n) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

def tableMatrix {m n r : ℕ} (rows : Fin m → Fin 3 → Fin n)
    (f : Fin r → Frame ℤ (Fin n)) : Matrix (Fin m) (Fin (r*(3*n))) ℤ :=
  Matrix.of fun s c =>
    let c := unpackColumn c
    let a := fun i j : Fin 3 =>
      if i = c.2.1 then (if rows s j = c.2.2 then 1 else 0) else f c.1 i (rows s j)
    a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
      a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
      a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)

noncomputable def tableRowEquiv {m n : ℕ} (rows : Fin m → Fin 3 → Fin n)
    (ho : ∀ i, StrictMono (rows i)) (hi : Function.Injective rows) (hc : m = n.choose 3) :
    Fin m ≃ powersetCard (Fin n) 3 := by
  classical
  let e i := ofFinEmbEquiv (OrderEmbedding.ofStrictMono (rows i) (ho i))
  have hinj : Function.Injective e := by
    intro i j h
    apply hi
    exact congrArg (fun g : Fin 3 ↪o Fin n => (g : Fin 3 → Fin n)) (ofFinEmbEquiv.injective h)
  have hcard : Fintype.card (Fin m) = Fintype.card (powersetCard (Fin n) 3) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Set.powersetCard.card]
    simpa using hc
  let E := Fintype.equivOfCardEq hcard
  have he := Finite.surjective_of_injective (E.symm.injective.comp hinj)
  exact Equiv.ofBijective e ⟨hinj, fun j => by
    obtain ⟨i,hi⟩ := he (E.symm j)
    exact ⟨i,E.symm.injective hi⟩⟩

theorem rank_tableMatrix {m n r : ℕ} {rows : Fin m → Fin 3 → Fin n}
    (ho : ∀ i, StrictMono (rows i)) (hi : Function.Injective rows) (hc : m = n.choose 3)
    (f : Fin r → Frame ℤ (Fin n)) {K : Type*} [Field K] :
    ((tableMatrix rows f).map (Int.castRingHom K)).rank =
      ((frameMatrix f).map (Int.castRingHom K)).rank := by
  let e := tableRowEquiv rows ho hi hc
  have hm : tableMatrix rows f = (frameMatrix f).submatrix e (unpackColumn (r := r) (n := n)) := by
    ext i j
    change _ = frameMatrix f (e i) (unpackColumn j)
    rw [frameMatrix, Matrix.of_apply]
    have he : ofFinEmbEquiv.symm (e i) = OrderEmbedding.ofStrictMono (rows i) (ho i) :=
      ofFinEmbEquiv.symm_apply_apply _
    rw [he]
    let a (l k : Fin 3) : ℤ := let c := unpackColumn j
      if l = c.2.1 then (if rows i k = c.2.2 then 1 else 0) else f c.1 l (rows i k)
    change a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
      a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
      a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0) = (Matrix.of a).det
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    ring
  rw [hm, ← Matrix.submatrix_map]
  exact Matrix.rank_submatrix ((frameMatrix f).map (Int.castRingHom K)) e unpackColumn


end

end Trivector
