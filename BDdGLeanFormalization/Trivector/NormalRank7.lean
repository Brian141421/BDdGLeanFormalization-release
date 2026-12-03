module
public import BDdGLeanFormalization.Trivector.NormalRanks
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Trivector
@[expose] public section

/- The normal form in dimension 7, with signed sparse column identities. -/
def normalMasks7 : Fin 3 → Fin 3 → ℕ := ![![1, 2, 4], ![8, 16, 32], ![9, 18, 64]]
def normal7 : Fin 3 → Frame ℤ (Fin 7) := bitFrame normalMasks7

def rowCodes7 : ℕ := 0x1c85915a565003d8f53b0eb3a89c24891220872187e1f47c1ec380b82d090230881a0641805c1003c0e0340c

def rows7 (i : Fin 35) : Fin 3 → Fin 7 := rowDigits (packedEntry rowCodes7 10 i.val)

theorem rows7_strict (i : Fin 35) : StrictMono (rows7 i) :=
  (show ∀ (j : Fin 35) (p q : Fin 3), p < q → rows7 j p < rows7 j q by decide +kernel) i

theorem rows7_injective : Function.Injective rows7 := by
  let code (i : Fin 35) := packedEntry rowCodes7 10 i.val
  have hs : StrictMono code := Fin.strictMono_iff_lt_succ.mpr
    (show ∀ i : Fin 34, packedEntry rowCodes7 10 i.val <
      packedEntry rowCodes7 10 (i.val+1) by decide +kernel)
  have he (i : Fin 35) : code i = (rows7 i 0).val*100+(rows7 i 1).val*10+(rows7 i 2).val :=
    (show ∀ i : Fin 35, packedEntry rowCodes7 10 i.val =
      (rows7 i 0).val*100+(rows7 i 1).val*10+(rows7 i 2).val by decide +kernel) i
  intro i j h
  exact hs.injective (by rw [he, he, h])

def normalMatrix7 := tableMatrix rows7 normal7

def chosen7 (i : Fin 34) : Fin 63 :=
  ⟨packedEntry 0x1b3362bd6ac56a94a5488d11e3a70d982e58a94264888d182c5060a10180 7 i.val % 63, Nat.mod_lt _ (by decide)⟩

def inverse7 (i : Fin 34) : List (Fin 35 × ℤ) :=
  packedSparse
    0x2382001136100088b080044c04002254200013a1000097080004684280254400013210000930800044862842384001134100089408004450428a260400013e100009c080004b04000230311a108200008308000410400020431371102000887080044304002214213a124200009108000480400023c20001001 29 i.val

def expansion7 (i : Fin 63) : List (Fin 34 × ℤ) :=
  packedSparse
    0x4e84d0824c24023422c800000112e1142000000896089104c0430408401000000025e228400000012d1122000000000000000000000005084000268266230600000000113e10000000000a0080004ec4c8460c00000000027c2000000000000000000000009e080000000044d840000000002742000000000138100000000009b080000000004d0400000000026420000000001201000000000000000000000000000000000000260200000000012e1000000000096080000000004a8400000000000000000000001201000000000000000000000004a0400000000024c200000000012410000000000910800000000000000000000000000000000000120100000000008f0800000000047040000000002342000000000118100000000008b08000000000450400000000022420000000001001000000000000000000000000000000000000220200000000010e10000000000860800000000042840000000000000000000000100100000000000000000000000420400000000020c2000000000104100000000008108000000000000000000000000000000000001001 53 i.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem normalInverse7 :
    ∀ p q, sparseApply (inverse7 p) (normalMatrix7.col (chosen7 q)) =
      if p = q then 1 else 0 := by decide +kernel

def expansionEntry7 (i : Fin 35) (j : Fin 63) : Prop :=
  sparseApply (expansion7 j) (fun p => normalMatrix7 i (chosen7 p)) = normalMatrix7 i j

instance (i : Fin 35) (j : Fin 63) : Decidable (expansionEntry7 i j) := Int.decEq _ _

set_option maxHeartbeats 1500000 in
theorem normalExpansion7 : ∀ i j, expansionEntry7 i j := by decide +kernel

theorem rank_normal7 (K : Type*) [Field K] :
    (frameMatrix (fun p i j => (normal7 p i j : K))).rank = 34 := by
  change (frameMatrix (fun p i j => Int.castRingHom K (normal7 p i j))).rank = _
  rw [← frameMatrix_map (Int.castRingHom K) normal7,
    ← rank_tableMatrix rows7_strict rows7_injective (by decide) normal7]
  exact le_antisymm (rank_le_of_sparse_span normalMatrix7 (Int.castRingHom K)
    chosen7 expansion7 normalExpansion7) (rank_ge_of_sparse_leftInverse normalMatrix7
    (Int.castRingHom K) chosen7 inverse7 normalInverse7)


end

end Trivector
