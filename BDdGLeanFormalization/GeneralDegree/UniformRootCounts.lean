module

public import BDdGLeanFormalization.GeneralDegree.UnitSoundnessChecks
public import BDdGLeanFormalization.GeneralDegree.UniformMixedArithmetic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! # Signed counts at a normalized UNIT root -/

namespace BDD.GeneralDegree.UniformRoot

open UnitTransfer
open UniformMixed (N L R capacities)

@[expose] public section

def rootOffset (k d r : ℕ) : ℤ := (r : ℤ)*tangentSize k d - capacity k d

theorem critical_offset {k d r : ℕ} (hr : (RootKey.mk k d r).critical) :
    -(tangentSize k d : ℤ) < rootOffset k d r ∧ rootOffset k d r < tangentSize k d := by
  let t := tangentSize k d
  let n := capacity k d
  have ht : 0 < t := Nat.succ_pos _
  change r = n/t ∨ r = (n+t-1)/t at hr
  change -(t : ℤ) < (r : ℤ)*t-n ∧ (r : ℤ)*t-n < t
  rcases hr with rfl | rfl
  · have he₁ : n/t*t ≤ n := Nat.div_mul_le_self _ _
    have he₂ : n < (n/t+1)*t := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ n ht
    have h₁ : ((n/t : ℕ) : ℤ)*t ≤ n := by exact_mod_cast he₁
    have h₂ : (n : ℤ) < (((n/t : ℕ) : ℤ)+1)*t := by exact_mod_cast he₂
    constructor <;> linarith
  · let m := n+t-1
    have hm : m+1=n+t := by dsimp [m]; omega
    have he₁ : m/t*t ≤ m := Nat.div_mul_le_self _ _
    have he₂ : m < (m/t+1)*t := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ m ht
    have h₁ : ((m/t : ℕ) : ℤ)*t ≤ m := by exact_mod_cast he₁
    have h₂ : (m : ℤ) < (((m/t : ℕ) : ℤ)+1)*t := by exact_mod_cast he₂
    have h₃ : (m : ℤ)+1 = (n : ℤ)+t := by exact_mod_cast hm
    change -(t : ℤ) < ((m/t : ℕ) : ℤ)*t-n ∧ ((m/t : ℕ) : ℤ)*t-n < t
    have h₄ : (m : ℤ)+1 ≤ ((m/t : ℕ) : ℤ)*t+t := by nlinarith
    constructor <;> linarith

theorem compatible_left (e : ℤ) : Compatible e e 0 :=
  ⟨by simp,min_le_right _ _,le_max_right _ _,min_le_left _ _,le_max_left _ _⟩

theorem compatible_right (e : ℤ) : Compatible e 0 e :=
  ⟨by simp,min_le_left _ _,le_max_left _ _,min_le_right _ _,le_max_right _ _⟩

theorem capacity_swap (q h : ℕ) : capacity q h = capacity h q := by
  unfold capacity
  rw [Nat.add_comm q h, Nat.choose_symm_add]

theorem root_budget {k d r : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    let a := rootInside k d r
    let b : ℤ := r-a
    let m := rootUnits k d r
    b*(((k : ℤ)-1)*d+1)+a*k-m = R k d ∧
    a*((k : ℤ)*(d-1)+1)+b*d+m = L k d+rootOffset k d r := by
  have hr := rootUnits_balance k d r
  have hsum := root_offset_sum (h := d) hk (rootInside k d r) ((r : ℤ)-rootInside k d r)
    (rootUnits k d r)
  have hl : ((k+d-1).choose k : ℤ) = L k d := by
    unfold L capacity
    rw [show k+(d-1)=k+d-1 by omega]
  have he : ((k+d-1).choose (k-1) : ℤ) = R k d := by
    unfold R capacity
    rw [show k-1+d=k+d-1 by omega]
  rw [← he]
  dsimp at hsum
  rw [hl] at hsum
  constructor
  · exact hr
  · unfold rootOffset tangentSize
    push_cast
    linear_combination hsum - hr

structure RootCounts (k d r : ℕ) where
  inside : ℕ
  outside : ℕ
  units : ℕ
  inside_eq : (inside : ℤ) = rootInside k d r
  outside_eq : (outside : ℤ) = (r : ℤ)-rootInside k d r
  units_eq : (units : ℤ) = rootUnits k d r
  enough : 3*units ≤ outside
  checked : (RootStep.mk false inside outside (unitBlocks units) (rootOffset k d r) 0).check
    ⟨k,d,r⟩ = some (unitState k (d-1) inside (outside-3*units) units .enhanced false (rootOffset k d r),
      unitState d (k-1) (outside-3*units) inside units .tangent true 0)

theorem rootCounts_of_available_ge_five {k d r : ℕ} (hk : 5 ≤ k) (hkd : k ≤ d)
    (hr : (RootKey.mk k d r).critical)
    (ha : 0 ≤ rootInside k d r)
    (hb : 3*rootUnits k d r ≤ (r : ℤ)-rootInside k d r) :
    Nonempty (RootCounts k d r) := by
  have hm := (rootUnits_bounds (q := k) (h := d) (r := r) (by omega) (by omega)).1
  let a := (rootInside k d r).toNat
  let b := ((r : ℤ)-rootInside k d r).toNat
  let m := (rootUnits k d r).toNat
  have ha' : (a : ℤ) = rootInside k d r := Int.toNat_of_nonneg ha
  have hb' : (b : ℤ) = (r : ℤ)-rootInside k d r := Int.toNat_of_nonneg (by omega)
  have hm' : (m : ℤ) = rootUnits k d r := Int.toNat_of_nonneg hm
  have henough : 3*m ≤ b := by omega
  refine ⟨⟨a,b,m,ha',hb',hm',henough,?_⟩⟩
  have hw : (RootKey.mk k d r).wellFormed = true := by
    rw [RootKey.wellFormed_iff]
    exact ⟨show 4 ≤ k by omega,hkd,hr,fun h => (show k ≠ 4 by omega) h.1⟩
  have horder : a+b = r := by omega
  have hbgt := root_budget (k := k) (d := d) (r := r) (by omega) (by omega)
  exact check_root_units hw (by change 5 ≤ k; omega) (by change 5 ≤ d; omega)
    horder henough (compatible_left _)
    (by dsimp [RootStep.orientedDegree,RootStep.orientedHeight]; rw [ha',hb',hm']; exact hbgt.2)
    (by dsimp [RootStep.orientedDegree,RootStep.orientedHeight]; rw [ha',hb',hm']; simpa using hbgt.1)

theorem rootCounts_of_available {k d r : ℕ} (hk : 6 ≤ k) (hkd : k ≤ d)
    (hr : (RootKey.mk k d r).critical)
    (ha : 0 ≤ rootInside k d r)
    (hb : 3*rootUnits k d r ≤ (r : ℤ)-rootInside k d r) :
    Nonempty (RootCounts k d r) :=
  rootCounts_of_available_ge_five (by omega) hkd hr ha hb

set_option maxHeartbeats 1000000 in
/-- Uniform count bounds before the signed counts are converted to naturals. -/
theorem root_intervals {k d r : ℕ} (hk : 6 ≤ k) (hkd : k ≤ d)
    (hr : (RootKey.mk k d r).critical) :
    let a : ℚ := (rootInside k d r : ℤ)
    let b : ℚ := r-a
    let m : ℚ := (rootUnits k d r : ℤ)
    let a₀ : ℚ := (capacity k (d-1) : ℚ) / tangentSize k d
    let b₀ : ℚ := (capacity (k-1) d : ℚ) / tangentSize k d
    a₀-4 ≤ a ∧ a ≤ a₀+4 ∧ b₀-4 ≤ b ∧ b ≤ b₀+4 ∧
      b₀-4-3*((k : ℚ)-1)*(d-1) ≤ b-3*m ∧ b-3*m ≤ b₀+4 := by
  let K : ℚ := k
  let H : ℚ := d
  let S := K+H
  let D := K*H+1
  let g := (K-1)*(H-1)
  let M : ℚ := capacity k d
  let A : ℚ := capacity k (d-1)
  let B : ℚ := capacity (k-1) d
  let a : ℚ := (rootInside k d r : ℤ)
  let m : ℚ := (rootUnits k d r : ℤ)
  let E : ℚ := (r : ℚ)*D-M
  have hK : 6 ≤ K := by change (6 : ℚ) ≤ (k : ℚ); exact_mod_cast hk
  have hH : K ≤ H := by change (k : ℚ) ≤ (d : ℚ); exact_mod_cast hkd
  have hS : 0 < S := by dsimp [S]; linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hg : 0 < g := mul_pos (by linarith) (by linarith)
  have hDg : D < 2*g := by
    have := mul_nonneg (show 0 ≤ K-6 by linarith) (show 0 ≤ H-6 by linarith)
    dsimp [D,g]
    nlinarith
  have heZ := critical_offset hr
  have he : -D < E ∧ E < D := by
    dsimp [rootOffset, tangentSize] at heZ
    dsimp [E,D,M,K,H]
    exact_mod_cast heZ
  have hm : 0 ≤ m ∧ m < g := by
    dsimp [m,g,K,H]
    exact_mod_cast rootUnits_bounds (q := k) (h := d) (r := r) (by omega) (by omega)
  have hcap := capacities (q := k) (h := d) (by omega) (by omega)
  have hA : H*M = S*A := by
    dsimp [H,M,S,A,K]
    exact_mod_cast hcap.2.2.2
  have hB : K*M = S*B := by
    dsimp [H,M,S,B,K]
    exact_mod_cast hcap.2.2.1
  have hbal : ((r : ℚ)-a)*((K-1)*H+1)+a*K-m = B := by
    dsimp [a,K,H,B,m]
    exact_mod_cast (root_budget (k := k) (d := d) (r := r) (by omega) (by omega)).1
  have hdelta : g*(S*a-r*H) = K*E-S*m := by
    dsimp [g,S,E,D]
    dsimp [S] at hB
    linear_combination -(K+H)*hbal + hB
  have hsmall : -S*g < K*E ∧ K*E < S*g := by
    have hl := mul_lt_mul_of_pos_left he.1 (show 0 < K by linarith)
    have hu := mul_lt_mul_of_pos_left he.2 (show 0 < K by linarith)
    have hu' := mul_lt_mul_of_pos_left hDg (show 0 < K by linarith)
    have hk' := mul_le_mul_of_nonneg_right (show 2*K ≤ S by dsimp [S]; linarith) hg.le
    constructor <;> nlinarith
  have hma := mul_nonneg hS.le hm.1
  have hmb := mul_lt_mul_of_pos_left hm.2 hS
  have hlow : -2 < a-r*H/S := by
    have haux : (-2*S)*g < (S*a-r*H)*g := by nlinarith [hdelta,hsmall.1]
    have hv := lt_of_mul_lt_mul_right haux hg.le
    have hv' : r*H/S < a+2 := (div_lt_iff₀ hS).2 (by nlinarith)
    linarith
  have hhigh : a-r*H/S < 1 := by
    have haux : (S*a-r*H)*g < S*g := by nlinarith [hdelta,hsmall.2]
    have hv := lt_of_mul_lt_mul_right haux hg.le
    have hv' : a-1 < r*H/S := (lt_div_iff₀ hS).2 (by nlinarith)
    linarith
  have hur : (r : ℚ)-M/D < 1 := by
    have hv : (r : ℚ)-1 < M/D := (lt_div_iff₀ hD).2 (by dsimp [E] at he; nlinarith [he.2])
    linarith
  have hlr : -1 < (r : ℚ)-M/D := by
    have hv : M/D < (r : ℚ)+1 := (div_lt_iff₀ hD).2 (by dsimp [E] at he; nlinarith [he.1])
    linarith
  have shift (Z C : ℚ) (hn : 0 ≤ Z) (hu : Z ≤ S) (hC : Z*M=S*C) :
      -1 ≤ r*Z/S-C/D ∧ r*Z/S-C/D ≤ 1 := by
    have hZ : Z/S ≤ 1 := (div_le_iff₀ hS).2 (by simpa using hu)
    have hp : 0 ≤ Z/S := div_nonneg hn hS.le
    have heq : r*Z/S-C/D = (Z/S)*((r : ℚ)-M/D) := by
      field_simp [hS.ne',hD.ne']
      linear_combination hC
    rw [heq]
    have h₁ := mul_le_mul_of_nonneg_left hlr.le hp
    have h₂ := mul_le_mul_of_nonneg_left hur.le hp
    constructor <;> linarith
  have h₁ := shift H A (by linarith) (by dsimp [S]; linarith) hA
  have h₂ := shift K B (by linarith) (by dsimp [S]; linarith) hB
  have hp : r*H/S+r*K/S = (r : ℚ) := by
    field_simp [hS.ne']
    dsimp [S]
    ring
  have hcast : (tangentSize k d : ℚ) = D := by simp [tangentSize,D,K,H]
  dsimp only
  rw [hcast]
  change A/D-4 ≤ a ∧ a ≤ A/D+4 ∧ B/D-4 ≤ r-a ∧ r-a ≤ B/D+4 ∧
    B/D-4-3*(K-1)*(H-1) ≤ r-a-3*m ∧ r-a-3*m ≤ B/D+4
  have hmg : m < (K-1)*(H-1) := hm.2
  exact ⟨by linarith [h₁.1],by linarith [h₁.2],by linarith [h₂.1],
    by linarith [h₂.2],by nlinarith [h₂.1],by linarith [h₂.2,hm.1]⟩

end
end BDD.GeneralDegree.UniformRoot
