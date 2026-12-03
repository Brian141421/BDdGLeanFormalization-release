module

public import BDdGLeanFormalization.GeneralDegree.FrameRank
public import BDdGLeanFormalization.Trivector.Classification
public import BDdGLeanFormalization.PureConeHistorical45

/-! # Archived ordinary checkpoints for Gr(3,8) -/

open Set Set.powersetCard

namespace Trivector

@[expose] public section

private def masks : Fin 4 → Fin 3 → ℕ :=
  ![![121,66,172], ![129,170,92], ![33,98,4], ![249,90,124]]

private def frame {r : ℕ} (hr : r ≤ 4) (p : Fin r) (i : Fin 3) (j : Fin 8) : ℤ :=
  if (masks (Fin.castLE hr p) i).testBit j.val then 1 else 0

private theorem rows_strictMono : ∀ (i : Fin 56) (j k : Fin 3),
    j < k → PureCone.rows45 i j < PureCone.rows45 i k := by
  decide +kernel

private def row (i : Fin 56) : powersetCard (Fin 8) 3 :=
  ofFinEmbEquiv (OrderEmbedding.ofStrictMono (PureCone.rows45 i) (rows_strictMono i))

private def column {r : ℕ} (hr : 0 < r) (i : ℕ) : Fin r × (Fin 3 × Fin 8) :=
  (⟨i / 24 % r, Nat.mod_lt _ hr⟩, ⟨i / 8 % 3, by omega⟩, ⟨i % 8, by omega⟩)

private def matrix {r m : ℕ} (hr : r ≤ 4) (hr' : 0 < r) (cols : Fin m → ℕ) :
    Matrix (Fin 56) (Fin m) ℤ :=
  Matrix.of fun i j =>
    let c := column hr' (cols j)
    let a : Fin 3 → Fin 3 → ℤ := fun x y =>
      if x = c.2.1 then (if PureCone.rows45 i y = c.2.2 then 1 else 0)
      else frame hr c.1 x (PureCone.rows45 i y)
    a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
      a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
      a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)

private theorem matrix_eq {r m : ℕ} (hr : r ≤ 4) (hr' : 0 < r) (cols : Fin m → ℕ) :
    matrix hr hr' cols = (BDD.GeneralDegree.frameMatrix (frame hr)).submatrix row (column hr' ∘ cols) := by
  ext i j
  rw [Matrix.submatrix_apply, BDD.GeneralDegree.frameMatrix, Matrix.of_apply, row,
    ofFinEmbEquiv.symm_apply_apply]
  let c := column hr' (cols j)
  let a : Fin 3 → Fin 3 → ℤ := fun x y =>
    if x = c.2.1 then (if PureCone.rows45 i y = c.2.2 then 1 else 0)
    else frame hr c.1 x (PureCone.rows45 i y)
  change _ = (Matrix.of a).det
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  change a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
    a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
    a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0) = _
  ring

private def ValidEntry {r m : ℕ} (hr : r ≤ 4) (hr' : 0 < r) (cols packed : Fin m → ℕ)
    (i : Fin 56) (j : Fin m) : Prop :=
  RankCertificate.bitValue ((packed j).testBit i.val) = (matrix hr hr' cols i j : ZMod 2)

private instance {r m : ℕ} (hr : r ≤ 4) (hr' : 0 < r) (cols packed : Fin m → ℕ)
    (i : Fin 56) (j : Fin m) : Decidable (ValidEntry hr hr' cols packed i j) :=
  ZMod.decidableEq _ _ _

private theorem historicalLower (K : Type*) [Field K] [CharZero K] {r m : ℕ}
    (hr : r ≤ 4) (hr' : 0 < r) (cols packed inverse : Fin m → ℕ)
    (hcols : ∀ i j, ValidEntry hr hr' cols packed i j)
    (hinverse : ∀ i j, RankCertificate.binaryDot 56 (inverse i) (packed j) = decide (i=j)) :
    m ≤ fullGenericRank K 8 r := by
  have hh := RankCertificate.rank_charZero_of_binaryDot (K := K)
    (matrix hr hr' cols) packed inverse hcols hinverse
  rw [matrix_eq, ← Matrix.submatrix_map, BDD.GeneralDegree.frameMatrix_map] at hh
  rw [← BDD.GeneralDegree.rank_degreeThree]
  exact hh.symm.le.trans ((Matrix.rank_submatrix_le _ _ _).trans
    (BDD.GeneralDegree.rank_le_fullGenericRank _))

private def chosen3 (i : Fin 48) : ℕ := #[0,1,2,3,4,5,8,9,10,11,12,16,17,18,19,20,24,25,26,27,28,29,32,33,34,35,36,40,41,42,43,44,48,49,51,52,53,55,56,57,59,60,63,64,65,67,68,71][i.val]!
private def packed3 (i : Fin 48) : ℕ := #[0x14222b,0xa11000000,0x284002a00000,0xa004028200000,0x50820144400000,0x82080408800000,0x1eebc0,0xf75e0002b,0x3dd000000540,0xf407000005040,0x71831000028880,0x5201e,0x290000010,0xa4001e00201,0x280001c002002,0x108000c4010004,0x16fd57,0xb7ea00000,0x2df001600000,0xb40a014200000,0x51c51084400000,0xa6502248800000,0x124400,0x922000017,0x2480000002c0,0x9008000002840,0x41040000010880,0x84020,0x42000002a,0x108002000541,0x4000020005002,0x21000100028804,0x301,0x1800000,0x6000200000,0x30000400000,0x80000800000,0x300002000000,0x100,0x800001,0x2000000040,0x10000000080,0x100000000400,0x40008,0x200000018,0x2000008003002,0x10000040018004,0x80000400180020][i.val]!
private def inverse3 (i : Fin 48) : ℕ := #[0x22d7be7b0836,0x1cfd001b8fa85,0xa8a367a12a53,0x14d8365d9d297,0x1cfd095b8fa85,0x22d6d67b0830,0x16d07abd68a8f,0x1cd87add7828b,0x804004316826,0x14fd7a9a6eaad,0x14fd7a9b7828b,0x2d06ebd6828b,0x9ca2a7a2ae57,0x1ea0097d9f201,0x9ca51badd659,0x9ca51bb42e59,0x1b1a0206ab4e4,0x91271e6c5cc8,0x80573836800e,0x93771e0c5cc8,0x73c16800e,0x19ca78bbc366b,0x19372f609bcf4,0x9373f20324d2,0x126c10679f800,0xb1a3f06324d2,0x122d106689026,0x568000026,0x8257b8720012,0x10482d4116832,0x7bc132814,0x2d4000014,0x18311840d8ab8,0x1680002800a01,0x140a000000840,0x16807abd68a0f,0x168621a04384a,0x1ae755ddf3a7b,0xdb74df91b5c7,0x1a01006000a01,0x180d004200840,0x26c0027060a2,0x1a61006430c04,0xd376de15b4d6,0x193779e1dbcfa,0xfe7035df665d,0x19372f60b3cf4,0x16d02c3de8aa9][i.val]!

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem valid3 : ∀ i j, ValidEntry (by decide : 3 ≤ 4) (by decide) chosen3 packed3 i j := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem inverseValid3 : ∀ i j : Fin 48,
    RankCertificate.binaryDot 56 (inverse3 i) (packed3 j) = decide (i=j) := by
  decide +kernel

/-- Rank lower bound from the archived binary witness at order 3. -/
theorem historical_eight_rank_3 (K : Type*) [Field K] [CharZero K] : 48 ≤ fullGenericRank K 8 3 :=
  historicalLower K (by decide) (by decide) chosen3 packed3 inverse3 valid3 inverseValid3

private def chosen4 (i : Fin 56) : ℕ := #[0,1,2,3,4,5,8,9,10,11,12,16,17,18,19,20,24,25,26,27,28,29,32,33,34,35,36,40,41,42,43,44,48,49,51,52,53,55,56,57,59,60,63,64,65,67,68,71,72,75,76,79,80,84,88,91][i.val]!
private def packed4 (i : Fin 56) : ℕ := #[0x14222b,0xa11000000,0x284002a00000,0xa004028200000,0x50820144400000,0x82080408800000,0x1eebc0,0xf75e0002b,0x3dd000000540,0xf407000005040,0x71831000028880,0x5201e,0x290000010,0xa4001e00201,0x280001c002002,0x108000c4010004,0x16fd57,0xb7ea00000,0x2df001600000,0xb40a014200000,0x51c51084400000,0xa6502248800000,0x124400,0x922000017,0x2480000002c0,0x9008000002840,0x41040000010880,0x84020,0x42000002a,0x108002000541,0x4000020005002,0x21000100028804,0x301,0x1800000,0x6000200000,0x30000400000,0x80000800000,0x300002000000,0x100,0x800001,0x2000000040,0x10000000080,0x100000000400,0x40008,0x200000018,0x2000008003002,0x10000040018004,0x80000400180020,0x492df,0x240501c200000,0x104210c4400000,0xa4248d22000000,0x1a47c0,0x61071000018880,0x16d03e,0xb40003c002802][i.val]!
private def inverse4 (i : Fin 56) : ℕ := #[0x8b9ca8e3b4165d,0x51ca79fb10e57,0x4247fe8016a8cc,0x4c1cae9fb10e57,0x51ca70bb10e57,0xd0dca8e3b53e5d,0x94d8cc9c6cabb,0x1862d062612806,0x1a62906a412806,0x10c00044000000,0x5162d142600000,0x50000b40010014,0x3d33fb401644e8,0x5aaa01ffd8da07,0x69cd86c9c74aab,0x9e7e7a35d42e4d,0x554fd155b4c2bd,0xfc4fd721b06ab7,0x110f8b95906ab7,0xee8fd76db06ab7,0xa34d8ab5c26ab1,0x6025cf4732800,0x9b3f99419fcc0,0x6d112cfe604ce6,0x9337e994004ce6,0xf3d12892604ce6,0x4c73fcfc004ce6,0xdf400000116800,0x9e608896120006,0x92409b6012806,0x9ee2d892732800,0x994000000,0xc0f2b85c655678,0x56dbfd969896e1,0x5d9e5157ce3e39,0xf5967cf61afc44,0xc3544c63aa0e27,0x561d88c9c7a69b,0x834580e04eeb98,0xbf91bdde6bbee1,0xb4dc711f9d1639,0xf7953cfe7afc44,0x43494de1f48e9b,0x8f3f6fc05f4f6,0xda00056805200e,0x54000140011004,0x794d8d89c74abf,0xdafe7035c6165d,0x874d88e1d6aa99,0x12c25b0c600014,0xb40000014,0x8c208422000000,0xcf3fcfc19b4e6,0xfb400000132800,0x8208022104020,0x49825124612806][i.val]!

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem valid4 : ∀ i j, ValidEntry (by decide : 4 ≤ 4) (by decide) chosen4 packed4 i j := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem inverseValid4 : ∀ i j : Fin 56,
    RankCertificate.binaryDot 56 (inverse4 i) (packed4 j) = decide (i=j) := by
  decide +kernel

/-- Rank lower bound from the archived binary witness at order 4. -/
theorem historical_eight_rank_4 (K : Type*) [Field K] [CharZero K] : 56 ≤ fullGenericRank K 8 4 :=
  historicalLower K (by decide) (by decide) chosen4 packed4 inverse4 valid4 inverseValid4

/-- Both ordinary critical orders for Gr(3,8). -/
theorem historical_eight_checkpoints (K : Type*) [Field K] [CharZero K] : OrdinaryCheckpoints K 8 := by
  exact ⟨historical_eight_rank_3 K, historical_eight_rank_4 K⟩

/-- The archived witnesses determine every order of the Gr(3,8) rank profile. -/
theorem historical_eight_profile (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    fullGenericRank K 8 r = min (r*16) 56 := by
  exact ordinary_profile_of_critical (by decide : 3 ≤ 8)
    (historical_eight_rank_3 K) (historical_eight_rank_4 K) r

end

end Trivector
