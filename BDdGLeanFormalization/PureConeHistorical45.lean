module

public import BDdGLeanFormalization.PureConeInterpolation
public import BDdGLeanFormalization.Rank.PackedBinary
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Fin
import BDdGLeanFormalization.TangentCoordinates

/-! # A signed finite auxiliary witness for the degree-four, height-five state -/

namespace PureCone

@[expose] public section

/-- Increasing triples of coordinates, in lexicographic order. -/
def rows45 : Fin 56 → Fin 3 → Fin 8 := ![
  ![0, 1, 2],
  ![0, 1, 3],
  ![0, 1, 4],
  ![0, 1, 5],
  ![0, 1, 6],
  ![0, 1, 7],
  ![0, 2, 3],
  ![0, 2, 4],
  ![0, 2, 5],
  ![0, 2, 6],
  ![0, 2, 7],
  ![0, 3, 4],
  ![0, 3, 5],
  ![0, 3, 6],
  ![0, 3, 7],
  ![0, 4, 5],
  ![0, 4, 6],
  ![0, 4, 7],
  ![0, 5, 6],
  ![0, 5, 7],
  ![0, 6, 7],
  ![1, 2, 3],
  ![1, 2, 4],
  ![1, 2, 5],
  ![1, 2, 6],
  ![1, 2, 7],
  ![1, 3, 4],
  ![1, 3, 5],
  ![1, 3, 6],
  ![1, 3, 7],
  ![1, 4, 5],
  ![1, 4, 6],
  ![1, 4, 7],
  ![1, 5, 6],
  ![1, 5, 7],
  ![1, 6, 7],
  ![2, 3, 4],
  ![2, 3, 5],
  ![2, 3, 6],
  ![2, 3, 7],
  ![2, 4, 5],
  ![2, 4, 6],
  ![2, 4, 7],
  ![2, 5, 6],
  ![2, 5, 7],
  ![2, 6, 7],
  ![3, 4, 5],
  ![3, 4, 6],
  ![3, 4, 7],
  ![3, 5, 6],
  ![3, 5, 7],
  ![3, 6, 7],
  ![4, 5, 6],
  ![4, 5, 7],
  ![4, 6, 7],
  ![5, 6, 7]
]

/-- The seven graph-chart frames in the supplied (4,5) witness. -/
def masks45 : Fin 7 → Fin 2 → ℕ := ![![33, 146], ![217, 206], ![193, 18], ![65, 30], ![125, 194], ![113, 122], ![165, 98]]

def frame45 (i : Fin 7) (j : Fin 2) (k : Fin 8) : ℤ :=
  if (masks45 i j).testBit k then 1 else 0

def columnFrame45 (i : Fin 42) (j : Fin 3) (k : Fin 8) : ℤ :=
  if hj : j.val < 2 then frame45 ⟨i.val / 6, by omega⟩ ⟨j.val, hj⟩ k
  else if k.val = i.val % 6 + 2 then 1 else 0

/-- Signed exterior minors of two frame vectors and a complementary coordinate vector. -/
def matrix45 : Matrix (Fin 56) (Fin 42) ℤ :=
  fun r c =>
    let a := fun i j => columnFrame45 c i (rows45 r j)
    a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) -
      a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) +
      a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)

theorem matrix45_eq_det (r : Fin 56) (c : Fin 42) :
    matrix45 r c = (Matrix.of fun i j => columnFrame45 c i (rows45 r j)).det := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, matrix45]
  ring

private def packedColumns45 (i : Fin 42) : ℕ :=
  #[0x110000800481, 0x4400008004802, 0x20000040020004, 0x88008, 0x90000200110010, 0x20000400020020, 0x61003600641, 0x180d034006042, 0x61184030884, 0x305926480c1108, 0x40a24890102210, 0x41248920104420, 0x60003000081, 0x1800030000802, 0x180000004, 0x30000600008008, 0x40000800010010, 0x40000800020020, 0x240010000c1, 0x804010000842, 0x820080000884, 0x12080200009108, 0x12210, 0x48200800024420, 0x3ec001e00601, 0xf80c01c206002, 0x718600c4430004, 0xb61802488c0008, 0xc8200291100010, 0xc8200d22100020, 0x7001c003c1, 0x1c003802, 0xc000c0018804, 0x2400240049008, 0x2800280052010, 0xd000d001a4020, 0x380002800301, 0xe006028203002, 0x70030140418004, 0x80080400840008, 0x80080a01040010, 0x80300402180020][i.val]!

private def packedInverse45 (i : Fin 42) : ℕ :=
  #[0xec11bc477b, 0x101cfcea36d01, 0xdc49396569, 0xe03b8c7700, 0x101ff9631b82b, 0x346a8a8163, 0x1014ef8a4927e, 0xe2b69ebba6, 0x100e2e8f9555c, 0x1008fdf87d6c9, 0x4000200040, 0xdd375e8395, 0x19317fa6e2d, 0x101c380f900d9, 0x1605904aa4d, 0x2255526fa0, 0x1003e68f26f83, 0x3695f7e31f, 0x10022b3fff736, 0xd05b06a22a, 0xe1fb83f738, 0x100208267d47f, 0x1011db599dc21, 0x101c3cebb1d39, 0xbc10fd4fa9, 0x3913d779a, 0x1cf80e130e1, 0x17ebae6cf9e, 0x7ea7c7c70e, 0xd587d92a7, 0x15ea6c37c84, 0x101cc4bbba981, 0x1134d9dcc17, 0x926f1f117a, 0x10181a0e53391, 0x3010e57f91, 0x1f1fb237f32, 0x101f17944aa4d, 0x10163ce3b91b2, 0x181e6c7c4fa, 0x1634c58ff46, 0x101214e0011c6][i.val]!

private def PackedEntry45 (i : Fin 56) (j : Fin 42) : Prop :=
  RankCertificate.bitValue ((packedColumns45 j).testBit i.val) = (matrix45 i j : ZMod 2)

private instance (i : Fin 56) (j : Fin 42) : Decidable (PackedEntry45 i j) :=
  ZMod.decidableEq _ _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem packedColumns45_valid : ∀ i j, PackedEntry45 i j := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem packedInverse45_valid : ∀ i j : Fin 42,
    RankCertificate.binaryDot 56 (packedInverse45 i) (packedColumns45 j) = decide (i=j) := by
  decide +kernel

/-- The archived (4,5) cone matrix has full column rank in characteristic zero. -/
theorem matrix45_rank_charZero (K : Type*) [Field K] [CharZero K] :
    (matrix45.map (Int.castRingHom K)).rank = 42 :=
  RankCertificate.rank_charZero_of_binaryDot matrix45 packedColumns45 packedInverse45
    packedColumns45_valid packedInverse45_valid

open Module exteriorPower Set.powersetCard

section Geometry

variable {K : Type*} [Field K]

abbrev ambient45 (K : Type*) := Fin 8 → K

def vectors45 (i : Fin 7) (j : Fin 2) : ambient45 K :=
  fun t => frame45 i j t

noncomputable def planes45 (i : Fin 7) : Submodule K (ambient45 K) :=
  Submodule.span K (Set.range (vectors45 i))

theorem frame45_chart (i : Fin 7) (j t : Fin 2) :
    frame45 i j (Fin.castLE (by decide) t) = if t = j then 1 else 0 := by
  revert i j t
  decide +kernel

theorem planes45_finrank (i : Fin 7) : finrank K (planes45 (K := K) i) = 2 := by
  let p : ambient45 K →ₗ[K] (Fin 2 → K) :=
    LinearMap.pi fun t => LinearMap.proj (Fin.castLE (by decide) t)
  have h : p ∘ vectors45 (K := K) i = Pi.basisFun K (Fin 2) := by
    funext j t
    change (frame45 i j (Fin.castLE (by decide) t) : K) = Pi.basisFun K (Fin 2) j t
    rw [frame45_chart, Pi.basisFun_apply]
    split_ifs with ht
    · subst t
      simp
    · simp [Pi.single_eq_of_ne ht]
  have hi := LinearIndependent.of_comp
    (v := vectors45 (K := K) i) p (h.symm ▸ (Pi.basisFun K (Fin 2)).linearIndependent)
  rw [planes45, finrank_span_eq_card hi, Fintype.card_fin]

theorem rows45_strictMono (i : Fin 56) : StrictMono (rows45 i) := by
  have hh : ∀ i : Fin 56, ∀ j k : Fin 3, j < k → rows45 i j < rows45 i k := by
    decide +kernel
  exact fun _ _ h => hh i _ _ h

def rowEmbedding45 (i : Fin 56) : Fin 3 ↪o Fin 8 :=
  OrderEmbedding.ofStrictMono (rows45 i) (rows45_strictMono i)

noncomputable def coords45 : (⋀[K]^3 (ambient45 K)) →ₗ[K] (Fin 56 → K) :=
  LinearMap.pi fun i => ((Pi.basisFun K (Fin 8)).exteriorPower 3).coord
    (ofFinEmbEquiv (rowEmbedding45 i))

noncomputable def wedge45 (i : Fin 42) : ⋀[K]^3 (ambient45 K) :=
  ιMulti K 3 (fun j t => columnFrame45 i j t)

theorem coords45_wedge (i : Fin 42) :
    coords45 (wedge45 (K := K) i) = (matrix45.map (Int.castRingHom K)).col i := by
  funext j
  change ((Pi.basisFun K (Fin 8)).exteriorPower 3).repr
    (ιMulti K 3 (fun l t => (columnFrame45 i l t : K))) (ofFinEmbEquiv (rowEmbedding45 j)) =
      (matrix45 j i : K)
  rw [repr_ιMulti_eq_det, Equiv.symm_apply_apply, matrix45_eq_det]
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun a b => columnFrame45 i a (rows45 j b)
  have he : Matrix.of (fun a b : Fin 3 =>
      (Pi.basisFun K (Fin 8)).coord (rowEmbedding45 j b) (fun t => (columnFrame45 i a t : K))) =
        (Int.castRingHom K).mapMatrix M := by
    ext a b
    change (Pi.basisFun K (Fin 8)).coord (rows45 j b) (fun t => (columnFrame45 i a t : K)) = _
    simp [M]
  rw [he]
  exact ((Int.castRingHom K).map_det M).symm

def planeIndex45 (i : Fin 42) : Fin 7 := ⟨i.val/6, by omega⟩

def paddedFrame45 (i : Fin 42) (j : Fin 3) : ambient45 K :=
  if hj : j.val < 2 then vectors45 (planeIndex45 i) ⟨j.val, hj⟩ else 0

theorem span_paddedFrame45 (i : Fin 42) :
    Submodule.span K (Set.range (paddedFrame45 (K := K) i)) = planes45 (planeIndex45 i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j.val < 2
    · rw [paddedFrame45, dite_eq_left hj]
      exact Submodule.subset_span (Set.mem_range_self _)
    · rw [paddedFrame45, dite_eq_right hj]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj : (Fin.castLE (by decide : 2 ≤ 3) j).val < 2 := j.isLt
    exact Submodule.subset_span ⟨Fin.castLE (by decide) j, dite_eq_left hj⟩

def complement45 (i : Fin 42) : ambient45 K :=
  fun t => if t.val = i.val % 6 + 2 then 1 else 0

theorem columnFrame45_eq_update (i : Fin 42) :
    Function.update (paddedFrame45 (K := K) i) 2 (complement45 i) =
      fun j t => (columnFrame45 i j t : K) := by
  funext j t
  by_cases hj : j.val < 2
  · have hj' : j ≠ (2 : Fin 3) := by
      intro hh
      subst j
      omega
    rw [Function.update_of_ne hj', paddedFrame45, dite_eq_left hj,
      columnFrame45, dite_eq_left hj]
    rfl
  · have hj' : j = (2 : Fin 3) := Fin.ext (by have := j.isLt; omega)
    rw [hj', Function.update_self, complement45, columnFrame45, dite_eq_right (by decide)]
    split <;> simp

theorem wedge45_mem_cone (i : Fin 42) :
    wedge45 (K := K) i ∈ cone 3 (planes45 (planeIndex45 i)) := by
  have hmem : ιMulti K 3 (Function.update (paddedFrame45 (K := K) i) 2 (complement45 (K := K) i)) ∈
      wedgePiece (Submodule.span K (Set.range (paddedFrame45 (K := K) i))) 2 := by
    rw [wedgePiece_eq_span_replacements]
    exact Submodule.subset_span ⟨(2, complement45 (K := K) i), rfl⟩
  rw [columnFrame45_eq_update, span_paddedFrame45 i] at hmem
  have hc : cone 3 (planes45 (K := K) (planeIndex45 i)) = wedgePiece (planes45 (planeIndex45 i)) 2 :=
    degreeFiltration_succ _ _
  rw [hc]
  exact hmem

variable [CharZero K]

set_option maxHeartbeats 800000 in
theorem rank_cones45 :
    finrank K ↥(⨆ i, cone 3 (planes45 (K := K) i)) = 42 := by
  let C := fun i => cone 3 (planes45 (K := K) i)
  let S := ⨆ i, C i
  have hm : Submodule.span K (Set.range (matrix45.map (Int.castRingHom K)).col) ≤
      S.map coords45 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨wedge45 i, (le_iSup C (planeIndex45 i)) (wedge45_mem_cone i), coords45_wedge i⟩
  have hl := (Submodule.finrank_mono hm).trans (Submodule.finrank_map_le coords45 S)
  rw [← Matrix.rank_eq_finrank_span_cols, matrix45_rank_charZero] at hl
  have hd (i : Fin 7) : finrank K (C i) = 6 := by
    have he : C i = wedgePiece (planes45 (K := K) i) 2 := degreeFiltration_succ _ _
    have hv : finrank K (ambient45 K) = 8 := ExteriorSquare.finrank_coord K 8
    rw [he]
    exact (finrank_cone (planes45 (K := K) i) (planes45_finrank i)).trans
      (congrArg (· - 2) hv)
  exact (finrank_iSup_fin_le C (fun i => (hd i).le)).antisymm hl

/-- Fully linked auxiliary independence for the seventh ordinary-graph witness of the reduced plan. -/
theorem auxiliary45 : AuxiliaryIndependent K 4 5 := by
  have hc : outsideCount 4 5 = 7 := by decide
  have hp : pairCount 4 5 = 0 := by decide
  have hb : projectedBudget 4 5 = 42 := by decide
  let I : Fin (outsideCount 4 5) ≃ Fin 7 := Fin.castOrderIso hc |>.toEquiv
  have hz : IsEmpty (Fin (pairCount 4 5)) := ⟨fun i => by have := i.isLt; omega⟩
  let := hz
  let A : Fin (outsideCount 4 5) → Submodule K (ambient45 K) := fun i => planes45 (I i)
  let X : Fin (pairCount 4 5) → Submodule K (ambient45 K) := fun i => (hz.false i).elim
  refine ⟨A, X, X, fun i => planes45_finrank (I i), fun i => (hz.false i).elim, ?_⟩
  have hx : (⨆ i, cone 3 (X i) ⊔ cone 3 (X i)) = ⊥ := iSup_of_empty _
  change finrank K ↥((⨆ i, cone 3 (A i)) ⊔ (⨆ i, cone 3 (X i) ⊔ cone 3 (X i))) = _
  have hA : (⨆ i, cone 3 (A i)) = (⨆ i, cone 3 (planes45 (K := K) i)) :=
    I.iSup_congr (fun _ => rfl)
  rw [hx, sup_bot_eq, hb, hA]
  exact rank_cones45

end Geometry

end

end PureCone
