module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Capacity
import Mathlib.Tactic

/-! # Adjusted quartic root counts over the integers -/

namespace BDD.GeneralDegree.QuarticUniform

open UniformRoot Margins
open UniformMixed (N L R capacities)

@[expose] public section

def correction (m : ℤ) : ℤ := if m = 1 ∨ m = 3 then 1 else 0

theorem adjusted_loss {d : ℕ} (hd : 3 ≤ d) {m₀ : ℤ}
    (h₀ : 0 ≤ m₀) (hm : m₀ < 3*((d : ℤ)-1)) :
    let m := m₀+correction m₀*(3*((d : ℤ)-1))
    0 ≤ m ∧ m ≤ 3*(d : ℤ) ∧ m ≠ 1 ∧ m ≠ 3 := by
  dsimp [correction]
  split
  · rename_i h
    rcases h with rfl|rfl <;> omega
  · omega

theorem corrected_root_balances {d r : ℕ} (hd : 3 ≤ d) :
    ∃ a b m : ℤ, a+b=r ∧ 0 ≤ m ∧ m ≤ 3*(d : ℤ) ∧ m ≠ 1 ∧ m ≠ 3 ∧
      b*(3*(d : ℤ)+1)+4*a-m = R 4 d ∧
      a*(4*((d : ℤ)-1)+1)+b*d+m = L 4 d+rootOffset 4 d r := by
  let a₀ := rootInside 4 d r
  let b₀ := (r : ℤ)-a₀
  let m₀ := rootUnits 4 d r
  let j := correction m₀
  have hm : 0 ≤ m₀ ∧ m₀ < 3*((d : ℤ)-1) := by
    simpa [m₀] using rootUnits_bounds (q := 4) (h := d) (r := r) (by decide) (by omega)
  have h := root_budget (k := 4) (d := d) (r := r) (by decide) (by omega)
  have hR : b₀*(3*(d : ℤ)+1)+a₀*4-m₀ = R 4 d := h.1
  have hL : a₀*(4*((d : ℤ)-1)+1)+b₀*d+m₀ = L 4 d+rootOffset 4 d r := h.2
  obtain ⟨hm₀,hm₁,hm₂,hm₃⟩ := adjusted_loss hd hm.1 hm.2
  refine ⟨a₀-j,b₀+j,m₀+j*(3*((d : ℤ)-1)),?_,hm₀,hm₁,hm₂,hm₃,?_,?_⟩
  · dsimp [b₀]; ring
  · linear_combination hR
  · linear_combination hL

set_option maxHeartbeats 1000000 in
theorem adjusted_root_intervals {d r : ℕ} (hd : 5000 ≤ d) (hr : (RootKey.mk 4 d r).critical)
    {a b m : ℤ} (hab : a+b=r) (hm : 0 ≤ m) (hm' : m ≤ 3*(d : ℤ))
    (hb : b*(3*(d : ℤ)+1)+4*a-m = R 4 d) :
    al d ≤ (a : ℚ) ∧ (a : ℚ) ≤ au d ∧ bprelo d ≤ (b : ℚ) ∧ (b : ℚ) ≤ bprehi d := by
  let H : ℚ := d
  let g := 3*(H-1)
  let D := 4*H+1
  let A : ℚ := a
  let B : ℚ := b
  let M : ℚ := m
  let E : ℚ := (r : ℚ)*D-capacity 4 d
  let L₀ : ℚ := capacity 4 (d-1)
  let R₀ : ℚ := capacity 3 d
  have hH : 5000 ≤ H := by dsimp [H]; exact_mod_cast hd
  have hg : 0 < g := by dsimp [g]; linarith
  have hD : 0 < D := by dsimp [D]; linarith
  have hsum : A+B = r := by dsimp [A,B]; exact_mod_cast hab
  have hbr : B*(3*H+1)+4*A-M = R₀ := by dsimp [B,H,A,M,R₀,UniformMixed.R]; exact_mod_cast hb
  have hE : -D < E ∧ E < D := by
    have h := critical_offset hr
    simp only [rootOffset,tangentSize,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
    dsimp [E,D,H]
    exact_mod_cast h
  have hc := capacities (q := 4) (h := d) (by decide) (by omega)
  have hpas : (capacity 4 d : ℚ) = L₀+R₀ := by dsimp [L₀,R₀]; exact_mod_cast hc.1
  have hR : 4*(capacity 4 d : ℚ) = (4+H)*R₀ := by dsimp [H,R₀]; exact_mod_cast hc.2.2.1
  have heB : B-R₀/D = -(4/g)*(E/D)+M/g := by
    field_simp [hD.ne',hg.ne']
    dsimp [D,g,E]
    linear_combination (4*H+1)*hbr - (4*(4*H+1))*hsum - hR
  have heA : A-L₀/D = (1+4/g)*(E/D)-M/g := by
    have hs : A-L₀/D + (B-R₀/D) = E/D := by
      field_simp [hD.ne']
      dsimp [E]
      linear_combination D*hsum + hpas
    rw [heB] at hs
    nlinarith only [hs]
  have h₀ : 0 ≤ M/g := div_nonneg (by dsimp [M]; exact_mod_cast hm) hg.le
  have h₁ : M/g ≤ 2 := by
    have h : M ≤ 3*H := by dsimp [M,H]; exact_mod_cast hm'
    apply (div_le_iff₀ hg).2
    dsimp [g]; linarith
  have h₂ : (0:ℚ) ≤ 4/g := div_nonneg (by norm_num) hg.le
  have h₃ : (4:ℚ)/g ≤ 1 := by apply (div_le_iff₀ hg).2; dsimp [g]; linarith
  have hE₀ : -1 ≤ E/D := (le_div_iff₀ hD).2 (by simpa using hE.1.le)
  have hE₁ : E/D ≤ 1 := (div_le_iff₀ hD).2 (by simpa using hE.2.le)
  have ha₀ := mul_le_mul_of_nonneg_left hE₀ (show 0 ≤ 1+4/g by linarith)
  have ha₁ := mul_le_mul_of_nonneg_left hE₁ (show 0 ≤ 1+4/g by linarith)
  have hb₀ := mul_le_mul_of_nonneg_left hE₀ h₂
  have hb₁ := mul_le_mul_of_nonneg_left hE₁ h₂
  unfold al au bprelo bprehi a0 b0
  rw [← cap_root_left (by omega), ← cap_root_right]
  change L₀/D-5 ≤ A ∧ A ≤ L₀/D+5 ∧ R₀/D-5 ≤ B ∧ B ≤ R₀/D+5
  exact ⟨by linarith only [heA,h₁,h₃,ha₀], by linarith only [heA,h₀,h₃,ha₁],
    by linarith only [heB,h₀,h₃,hb₁], by linarith only [heB,h₁,h₃,hb₀]⟩

structure QuarticCounts (d r : ℕ) where
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  total : a+b = r
  available : 3*u+4*v ≤ b
  loss_bound : 5*u+2*v ≤ 3*d
  two_bound : v ≤ 4
  left_balance : (a : ℤ)*(4*((d : ℤ)-1)+1)+b*d+(5*u+2*v : ℕ) = L 4 d+rootOffset 4 d r
  right_balance : (b : ℤ)*(3*(d : ℤ)+1)+4*a-(5*u+2*v : ℕ) = R 4 d
  a_lower : al d ≤ (a : ℚ)
  a_upper : (a : ℚ) ≤ au d
  b_lower : bprelo d ≤ (b : ℚ)
  b_upper : (b : ℚ) ≤ bprehi d

abbrev QuarticCounts.marked {d r : ℕ} (C : QuarticCounts d r) : ℕ := 3*C.u+4*C.v

theorem QuarticCounts.marked_bound {d r : ℕ} (C : QuarticCounts d r) :
    5*C.marked ≤ 9*d+56 := by
  have := C.loss_bound
  have := C.two_bound
  dsimp [QuarticCounts.marked]
  omega

theorem QuarticCounts.marked_le {d r : ℕ} (C : QuarticCounts d r) (hd : 5000 ≤ d) :
    C.marked ≤ 2*d := by have := C.marked_bound; omega

theorem QuarticCounts.ordinary_outside_lower {d r : ℕ} (C : QuarticCounts d r) (hd : 5000 ≤ d) :
    bl d ≤ ((C.b-C.marked : ℕ) : ℚ) := by
  rw [Nat.cast_sub C.available]
  have hJ : (C.marked : ℚ) ≤ 2*(d : ℚ) := by exact_mod_cast C.marked_le hd
  unfold bl
  linarith only [C.b_lower,hJ]

theorem root_counts {d r : ℕ} (hd : 5000 ≤ d) (hr : (RootKey.mk 4 d r).critical) :
    Nonempty (QuarticCounts d r) := by
  obtain ⟨a,b,m,hab,hm₀,hm₁,hm₂,hm₃,hR,hL⟩ := corrected_root_balances (d := d) (r := r) (by omega)
  obtain ⟨ha,ha',hb,hb'⟩ := adjusted_root_intervals hd hr hab hm₀ hm₁ hR
  have hm : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm₀
  obtain ⟨u,v,huv,hv⟩ := loss_decompose m.toNat (by omega) (by omega)
  have hmN : 5*u+2*v ≤ 3*d := by omega
  have hJ : 3*u+4*v ≤ 2*d := by omega
  have hJ' : ((3*u+4*v : ℕ) : ℚ) ≤ 2*(d : ℚ) := by exact_mod_cast hJ
  have hd' : (5000:ℚ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 ≤ a := by
    have h : (0:ℚ) ≤ (a : ℚ) := (root_inside_available_pos d hd').le.trans ha
    exact_mod_cast h
  have hb0 : ((3*u+4*v : ℕ) : ℤ) ≤ b := by
    have h := root_ordinary_outside_available_pos d hd'
    change 0 < bprelo d-2*(d : ℚ) at h
    have h' : ((3*u+4*v : ℕ) : ℚ) ≤ (b : ℚ) := by linarith only [hb,hJ',h]
    exact_mod_cast h'
  have ea := Int.toNat_of_nonneg ha0
  have eb := Int.toNat_of_nonneg (show 0 ≤ b by omega)
  have em : ((5*u+2*v : ℕ) : ℤ) = m := by omega
  have ca : (a.toNat : ℚ) = (a : ℚ) := by exact_mod_cast ea
  have cb : (b.toNat : ℚ) = (b : ℚ) := by exact_mod_cast eb
  refine ⟨⟨a.toNat,b.toNat,u,v,by omega,by omega,hmN,hv,?_,?_,?_,?_,?_,?_⟩⟩
  · rwa [ea,eb,em]
  · rwa [ea,eb,em]
  · rwa [ca]
  · rwa [ca]
  · rwa [cb]
  · rwa [cb]

end
end BDD.GeneralDegree.QuarticUniform
