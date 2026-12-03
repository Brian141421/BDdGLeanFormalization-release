module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Checks
public import BDdGLeanFormalization.GeneralDegree.UniformRootSharpBounds
import Mathlib.Tactic

/-! # Tighter signed root-count intervals in degree five -/

namespace BDD.GeneralDegree.DegreeFive

open UniformRoot
open UniformMixed (capacities)

@[expose] public section

def fiveIntervals (d : ℕ) : CountIntervals :=
  let a : ℚ := (capacity 5 (d-1) : ℚ)/tangentSize 5 d
  let b : ℚ := (capacity 4 d : ℚ)/tangentSize 5 d
  ⟨a-3,a+2,b-1-3*(4*((d : ℚ)-1)),b+2⟩

set_option maxHeartbeats 1000000 in
theorem five_root_intervals {d r : ℕ} (hd : 5 ≤ d)
    (hr : (RootKey.mk 5 d r).critical) :
    (fiveIntervals d).Contains (rootInside 5 d r : ℤ)
      ((r : ℚ)-(rootInside 5 d r : ℤ)-3*(rootUnits 5 d r : ℤ)) := by
  let H : ℚ := d
  let c := 4*(H-1)
  let D := 5*H+1
  let N : ℚ := capacity 5 d
  let L : ℚ := capacity 5 (d-1)
  let R : ℚ := capacity 4 d
  let A : ℚ := (rootInside 5 d r : ℤ)
  let B := (r : ℚ)-A
  let m : ℚ := (rootUnits 5 d r : ℤ)
  let E : ℚ := (r : ℚ)*D-N
  have hH : 5 ≤ H := by change (5:ℚ) ≤ d; exact_mod_cast hd
  have hc : 5 < c := by dsimp [c]; linarith
  have hD : 0 < D := by dsimp [D]; linarith
  have hm : 0 ≤ m ∧ m < c := by
    dsimp [m,c,H]
    have h := rootUnits_bounds (q := 5) (h := d) (r := r) (by decide) (by omega)
    norm_num at h
    exact_mod_cast h
  have he : -D < E ∧ E < D := by
    have h := critical_offset hr
    simp only [rootOffset,tangentSize,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
    dsimp [E,D,H,N]
    exact_mod_cast h
  have hcap := capacities (q := 5) (h := d) (by decide) (by omega)
  have hN : N=L+R := by dsimp [N,L,R]; exact_mod_cast hcap.1
  have hR : 5*N=(5+H)*R := by dsimp [N,R,H]; exact_mod_cast hcap.2.2.1
  have hb : B*(4*H+1)+5*A-m = R := by
    have h := (root_budget (k := 5) (d := d) (r := r) (by decide) (by omega)).1
    dsimp [B,A,R,H,m]
    norm_num at h
    have h' : ((r : ℚ)-(rootInside 5 d r : ℤ))*(4*(d : ℚ)+1)+
        (rootInside 5 d r : ℤ)*(5 : ℚ)-(rootUnits 5 d r : ℤ) = capacity 4 d := by
      have he := congrArg (fun x : ℤ => (x : ℚ)) h
      push_cast at he
      simpa [UniformMixed.R,mul_comm] using he
    linear_combination h'
  have hB : B-R/D = -(5/c)*(E/D)+m/c := by
    field_simp [hD.ne',ne_of_gt (show 0 < c by linarith)]
    dsimp [B,c,D,E]
    dsimp [B] at hb
    linear_combination (5*H+1)*hb - hR
  have hA : A-L/D = (1+5/c)*(E/D)-m/c := by
    have hs : A-L/D+(B-R/D) = E/D := by
      field_simp [hD.ne']
      dsimp [B,E]
      linear_combination hN
    rw [hB] at hs
    nlinarith only [hs]
  have h₀ : 0 ≤ m/c := div_nonneg hm.1 (by linarith)
  have h₁ : m/c ≤ 1 := (div_le_iff₀ (by linarith : 0 < c)).2 (by simpa using hm.2.le)
  have h₂ : (0:ℚ) ≤ 5/c := by positivity
  have h₃ : (5:ℚ)/c ≤ 1 := (div_le_iff₀ (by linarith : 0 < c)).2 (by simpa using hc.le)
  have he₀ : -1 ≤ E/D := (le_div_iff₀ hD).2 (by simpa using he.1.le)
  have he₁ : E/D ≤ 1 := (div_le_iff₀ hD).2 (by simpa using he.2.le)
  have ha₀ := mul_le_mul_of_nonneg_left he₀ (show 0 ≤ 1+5/c by linarith)
  have ha₁ := mul_le_mul_of_nonneg_left he₁ (show 0 ≤ 1+5/c by linarith)
  have hb₀ := mul_le_mul_of_nonneg_left he₀ h₂
  have hb₁ := mul_le_mul_of_nonneg_left he₁ h₂
  have hcast : (tangentSize 5 d : ℚ) = D := by simp [D,H,tangentSize]
  unfold fiveIntervals CountIntervals.Contains
  dsimp only
  rw [hcast]
  change L/D-3 ≤ A ∧ A ≤ L/D+2 ∧ R/D-1-3*c ≤ B-3*m ∧ B-3*m ≤ R/D+2
  exact ⟨by linarith only [hA,h₁,h₃,ha₀],by linarith only [hA,h₀,h₃,ha₁],
    by linarith only [hB,h₀,h₃,hb₁,hm.2],by linarith only [hB,h₁,h₃,hb₀,hm.1]⟩

end
end BDD.GeneralDegree.DegreeFive
