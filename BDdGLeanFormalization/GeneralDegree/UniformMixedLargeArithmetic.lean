module

public import BDdGLeanFormalization.GeneralDegree.UniformMixedEntry

/-! # Capacity and residue bounds for large-degree balanced descent -/

namespace BDD.GeneralDegree.UniformMixed

@[expose] public section

theorem large_capacity {q h : ℕ} (hq : 260 ≤ q) (hh : 4 ≤ h) :
    32*((q : ℤ)+h)*((h : ℤ)+1)*h*((q : ℤ)*h+1) ≤ N q h := by
  let d : ℤ := q
  have hd : (260 : ℤ) ≤ d := by change _ ≤ (q : ℤ); exact_mod_cast hq
  have hd0 : 0 ≤ d := by omega
  induction h, hh using Nat.le_induction with
  | base =>
    have hN : 24*N q 4 = (d+4)*(d+3)*(d+2)*(d+1) := by
      have he := choose_four_scaled (n := q+4) (by omega)
      change 24*((q+4).choose q : ℤ) = _
      rw [Nat.choose_symm_add (a := q) (b := 4)]
      push_cast at he
      linarith only [he]
    have hs : 0 < d+4 := by omega
    have ht : 0 ≤ 4*d+1 := by omega
    have hpoly : d^2*(4*d+1) ≤ 4*(d+1)*(d+2)*(d+3) := by
      apply sub_nonneg.mp
      calc
        _ = 23*d^2+44*d+24 := by ring
        _ ≥ 0 := by positivity
    have hlow : (61440 : ℤ) ≤ d^2 := by nlinarith only [sq_nonneg (d-260),hd]
    have he := mul_le_mul_of_nonneg_right hlow ht
    have hf := mul_le_mul_of_nonneg_left (he.trans hpoly) hs.le
    change 32*(d+4)*5*4*(d*4+1) ≤ N q 4
    linarith only [hf,hN]
  | succ h hh ih =>
    let x : ℤ := h
    let s := d+x
    let t := d*x+1
    let t' := d*(x+1)+1
    have hx : (4 : ℤ) ≤ x := by change _ ≤ (h : ℤ); exact_mod_cast hh
    have hs : 0 < s := by dsimp [s]; omega
    have hx0 : 0 < x := by omega
    have ht' : 0 ≤ t' := by dsimp [t']; positivity
    have he : (x+1)*N q (h+1) = (s+1)*N q h := by
      dsimp [s,d,x]
      exact_mod_cast capacity_height_step q h
    have hp : (x+1)^2*(x+2) ≤ s*x^2 := by
      dsimp [s]
      have hm := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ d-4 by omega) (sq_nonneg x)
      nlinarith only [hm,sq_nonneg (x-4),hx]
    have ha : t'*x ≤ t*(x+1) := by dsimp [t',t]; nlinarith only
    have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ s*x by positivity)
    have h2 := mul_le_mul_of_nonneg_right hp ht'
    have h3 : (x+1)*(x+2)*t' ≤ s*x*t := by
      apply le_of_mul_le_mul_left _ (show 0 < x+1 by omega)
      linarith only [h1,h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 32*(s+1)*(x+1) by positivity)
    have hi : 32*s*(x+1)*x*t ≤ N q h := ih
    have h5 := mul_le_mul_of_nonneg_left hi (show 0 ≤ s+1 by omega)
    push_cast
    change 32*(s+1)*(x+2)*(x+1)*t' ≤ N q (h+1)
    apply le_of_mul_le_mul_left _ (show 0 < x+1 by omega)
    linarith only [h4,h5,he]

/-- An integral left split within one height of the rational threshold X/Y. -/
theorem rounded_split {q h a : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (X Y : ℤ) (hy : 0 < Y) :
    ∃ α β : ℤ, X ≤ Y*α ∧ Y*α < X+Y*(h : ℤ) ∧
      ((q : ℤ)-1)*((h : ℤ)-1)*α+(h : ℤ)*β = L q h-(a : ℤ)*h := by
  let lo := (X+Y-1)/Y
  obtain ⟨α,β,ha,hu,he⟩ := balanced_split_exact_residue (q := q) (h := h) (a := a) hq hh lo
  have hp : (h : ℤ)/Nat.gcd (q-1) h ≤ (h : ℤ) := by
    apply Int.ediv_le_self
    exact Int.natCast_nonneg _
  have h0 := Int.emod_add_mul_ediv (X+Y-1) Y
  have h1 := Int.emod_nonneg (X+Y-1) (ne_of_gt hy)
  have h2 := Int.emod_lt_of_pos (X+Y-1) hy
  change (X+Y-1)%Y+Y*lo=X+Y-1 at h0
  have hm := mul_le_mul_of_nonneg_left ha hy.le
  have h3 := mul_le_mul_of_nonneg_left (show α ≤ lo+(h : ℤ)-1 by omega) hy.le
  refine ⟨α,β,by omega,by linarith only [h0,h1,h3],?_⟩
  push_cast [Nat.cast_sub hq,Nat.cast_sub hh] at he
  exact he

end
end BDD.GeneralDegree.UniformMixed
