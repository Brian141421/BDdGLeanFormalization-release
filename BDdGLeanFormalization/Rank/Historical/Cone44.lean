module

public import BDdGLeanFormalization.Rank.FrameCertificate

/-! # Stored binary minor for the paired auxiliary at degree four and height four -/

namespace PureCone.Cone44

open BDD.GeneralDegree

@[expose] public section

def masks : Fin 3 → Fin 3 → ℕ := ![![25, 74, 68], ![17, 42, 116], ![73, 58, 84]]

def paddedMasks (i : Fin 6) (j : Fin 3) : ℕ :=
  if j = 0 then masks ⟨i.val/2, by omega⟩ 0
  else if j = 1 then masks ⟨i.val/2, by omega⟩ (if i.val % 2 = 0 then 1 else 2)
  else 0

def frame : Fin 6 → Frame ℤ (Fin 7) 2 := binaryFrame paddedMasks

private def codes : Array ℕ := #[
  105, 154, 203, 252, 301, 161,
  210, 259, 308, 217, 266, 315,
  273, 322, 329, 162, 211, 260,
  309, 218, 267, 316, 274, 323,
  330, 219, 268, 317, 275, 324,
  331, 276, 325, 332, 333
]
private def labels : Array ℕ := #[
  14, 15, 16, 17, 19, 35,
  36, 37, 40, 56, 57, 58,
  59, 62, 77, 78, 79, 80,
  98, 99, 100, 101, 102, 119,
  120, 121, 122
]

private def rows (i : Fin 35) (j : Fin 3) : Fin 7 :=
  ⟨codes[i.val]! / 7^j.val % 7, by omega⟩

private theorem rows_sorted : ∀ (i : Fin 35) (j : Fin 2),
    rows i j.castSucc < rows i j.succ := by decide +kernel

private def cols (j : Fin 27) : Fin 6 × Fin 3 × Fin 7 :=
  let v := labels[j.val]!
  (⟨v / 21 % 6, by omega⟩, ⟨v / 7 % 3, by omega⟩, ⟨v % 7, by omega⟩)

private def state0 : List ℕ := [
  0x2a06, 0xa80012, 0x2a018121, 0x100080802, 0x680504408, 0x2860,
  0xa18011, 0x28000100, 0x614004080, 0x1204, 0x48000a, 0x120100a1,
  0x80080402, 0x500804810, 0x3040, 0xc1001d, 0x300001c0, 0x182000e20,
  0x6e12, 0x1b8000e, 0x6e0480e1, 0x300200602, 0x580881204, 0x2b20,
  0xac8015, 0x2a000140, 0x108000a20
]
private theorem hlen : state0.length = 27 := by decide +kernel

private def ValidEntry (i : Fin 35) (j : Fin 27) : Prop :=
  RankCertificate.decodeBinary 35 (state0[j.val]'(by simp [hlen])) i =
    (signedCertificateMatrix frame rows cols i j : ZMod 2)
private instance (i : Fin 35) (j : Fin 27) : Decidable (ValidEntry i j) :=
  ZMod.decidableEq _ _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem entries0 : ∀ (j : Fin 16) (i : Fin 35),
    ValidEntry i ⟨0+j.val, by omega⟩ := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem entries16 : ∀ (j : Fin 11) (i : Fin 35),
    ValidEntry i ⟨16+j.val, by omega⟩ := by decide +kernel

private theorem valid : ∀ (i : Fin 35) (j : Fin 27), ValidEntry i j := by
  intro i j
  by_cases hj : j.val < 16
  · have h := entries0 ⟨j.val-0, by omega⟩ i
    have he : (⟨0+(j.val-0), by omega⟩ : Fin 27) = j := by
      apply Fin.ext
      change 0+(j.val-0) = j.val
      omega
    exact he ▸ h
  have h := entries16 ⟨j.val-16, by omega⟩ i
  have he : (⟨16+(j.val-16), by omega⟩ : Fin 27) = j := by
    apply Fin.ext
    change 16+(j.val-16) = j.val
    omega
  exact he ▸ h

private def state1 : List ℕ := [
  0x30c280000, 0x306000000, 0x784800800, 0x105c00800, 0x3782d0000, 0x186280800,
  0x580880000, 0x32e080800, 0x3040d0800, 0x102080000, 0x20c000800
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem step0 : RankCertificate.binaryChunk 35 16 state0 =
    (16, state1) := by decide +kernel

private def state2 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem step1 : RankCertificate.binaryChunk 35 11 state1 =
    (11, state2) := by decide +kernel

private theorem counted : RankCertificate.binaryRankAux 35 27 state0 = 27 := by
  rw [show 27 = 16+11 by decide,
    RankCertificate.binaryRankAux_of_transition 35 16 11 step0]
  rw [show 11 = 11+0 by decide,
    RankCertificate.binaryRankAux_of_transition 35 11 0 step1]
  rfl


/-- The exact archived cone generators have rank at least 27 over every
field of characteristic zero. -/
theorem frame_rank (K : Type*) [Field K] [CharZero K] :
    27 ≤ (frameMatrix (fun i j t => (frame i j t : K))).rank := by
  have h := RankCertificate.rank_ge_of_binaryRankAux (K := K)
    (signedCertificateMatrix frame rows cols) state0 hlen valid (le_of_eq counted.symm)
  have hs (i : Fin 35) : StrictMono (rows i) :=
    Fin.strictMono_iff_lt_succ.mpr (rows_sorted i)
  rw [signedCertificateMatrix_eq _ _ _ hs, ← Matrix.submatrix_map, frameMatrix_map] at h
  exact h.trans (Matrix.rank_submatrix_le _ _ _)

end

end PureCone.Cone44
