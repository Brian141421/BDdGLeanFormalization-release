module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.All
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Replay
import Mathlib.Tactic

/-! # Exact finite rank coverage at heights 75 through 199 -/

namespace BDD.GeneralDegree.DegreeFive

@[expose] public section

theorem bridge_achieves_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {d r : ℕ} (hd : 75 ≤ d) (hu : d < 200)
    (hr : (RootKey.mk 5 d r).critical) : AchievesRoot K ⟨5,d,r⟩ := by
  obtain ⟨z,_,hz,hcheck⟩ := Bridge.verified_record hd hu hr
  rw [← hz]
  exact z.sound_degreeFive_supported hc hcheck

theorem bridge_profile_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {d : ℕ} (hd : 75 ≤ d) (hu : d < 200) (r : ℕ) :
    fullGenericRank K 4 (5+d) r = min (r*tangentSize 5 d) (capacity 5 d) :=
  ordinary_profile_of_checkpoints K (k := 5) (d := d) (by decide)
    (bridge_achieves_of_computations hc hd hu (Or.inl rfl))
    (bridge_achieves_of_computations hc hd hu (Or.inr rfl)) r

end
end BDD.GeneralDegree.DegreeFive
