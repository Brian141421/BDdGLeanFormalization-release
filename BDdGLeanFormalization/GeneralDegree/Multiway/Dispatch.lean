module

public import BDdGLeanFormalization.GeneralDegree.Multiway.SplitModels
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.LocalChecks
import Mathlib.Tactic

/-! Turn supported forward and reverse labels into actual local models. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.Multiway

open FixedRectangular

@[expose] public section

universe u
variable {K U : Type u} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U]

/-- The ordinary dimension bounds and the extra forward complement bound
needed for the independent motion axes. -/
def MotionRoom (tag : GroupTag) (h : ℕ) : LocalBlock → Prop
  | .multi s => tag = .enhanced → 3*s-3 ≤ h
  | _ => True

set_option maxHeartbeats 1500000 in
theorem multi_regular_model {k h : ℕ} {label : LocalBlock} {tag : GroupTag} {dual : Bool}
    (hm : label.multiway = true) (hv : label.valid = true) (hh : 3 ≤ h)
    (hn : finrank K U = k+1+h)
    (hs : RegularSupport label.shape.degree label.shape.height (k+2) h tag dual)
    (hr : MotionRoom tag h label) :
    Nonempty (SplitModel K U _ _ (correlatedTemplateAt K (k+2) h tag dual label)
      (correlatedTemplateAt K (k+2) (h-1) .cone dual label)
      (projectedRight label.shape.planes label.shape.loss k h tag) (continuesRegular tag)) := by
  cases label <;> try contradiction
  case multi s =>
    have hsize : 3 ≤ s := of_decide_eq_true hv
    let F := forwardTuple K (by omega : 1 ≤ s)
    let R := reverseTuple K (by omega : 2 ≤ s)
    cases tag <;> cases dual
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change 2+1 ≤ k+2 at hd
      change s*2-2 ≤ h at hc
      have hcc : s*2-2 ≤ h-1+1 := by omega
      have hk : 1 ≤ k := by omega
      simpa [correlatedTemplateAt, forwardTemplateAt, hsize, hc, hcc, hk, projectedRight,
        continuesRegular, LocalBlock.shape, loss, F] using
          tangent_model F hn (by omega) (by omega) hc
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change (s*2-2)+2 ≤ k+2 at hd
      change 2 ≤ h at hc
      have hr₁ : (s*2-3)+1 ≤ k+2 := by omega
      have hr₂ : (s*2-3)+2 ≤ k+2 := by omega
      have hcc : 2 ≤ h-1+1 := by omega
      simpa [correlatedTemplateAt, reverseTemplateAt, hsize, hr₁, hr₂, hc, hcc,
        projectedRight, continuesRegular, LocalBlock.shape, loss, R] using
          tangent_model R hn (by omega) (by omega) hc
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change 2+2 ≤ k+2 at hd
      change s*2-2 ≤ h+1 at hc
      have hk : 1 ≤ k := by omega
      simpa [correlatedTemplateAt, forwardTemplateAt, hsize, hc, hk, projectedRight,
        continuesRegular, LocalBlock.shape, F] using cone_model F hn (by omega) hc
          (child := forwardTemplateAt K (k+2) (h-1) .cone s)
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change (s*2-2)+2 ≤ k+2 at hd
      change 2 ≤ h+1 at hc
      have hr₂ : (s*2-3)+2 ≤ k+2 := by omega
      simpa [correlatedTemplateAt, reverseTemplateAt, hsize, hr₂, hc, projectedRight,
        continuesRegular, LocalBlock.shape, R] using cone_model R hn (by omega) hc
          (child := reverseTemplateAt K (k+2) (h-1) .cone s)
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change 2+2 ≤ k+2 at hd
      change s*2-2 ≤ h at hc
      have hroom := hr rfl
      have hm : s ≤ h+1-(s*2-2) := by omega
      have hk : 1 ≤ k := by omega
      simpa [correlatedTemplateAt, forwardTemplateAt, hsize, hm, hk, projectedRight,
        continuesRegular, LocalBlock.shape, loss, F] using
          enhanced_model F hn (PairFamily.forward (by omega : 1 ≤ s))
            (by omega) (by omega) (forwardDirections hm) (forwardDirections_injective hm)
            (child := forwardTemplateAt K (k+2) (h-1) .cone s)
    · exact False.elim hs
  case reverseMulti s =>
    have hsize : 3 ≤ s := of_decide_eq_true hv
    let F := forwardTuple K (by omega : 1 ≤ s)
    let R := reverseTuple K (by omega : 2 ≤ s)
    cases tag <;> cases dual
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change (s*2-2)+1 ≤ k+2 at hd
      change 2 ≤ h at hc
      have hr₁ : (s*2-3)+1 ≤ k+2 := by omega
      have hr₂ : (s*2-3)+2 ≤ k+2 := by omega
      have hcc : 2 ≤ h-1+1 := by omega
      simpa [correlatedTemplateAt, reverseTemplateAt, hsize, hr₁, hr₂, hc, hcc,
        projectedRight, continuesRegular, LocalBlock.shape, loss, R] using
          tangent_model R hn (by omega) (by omega) hc
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change 2+2 ≤ k+2 at hd
      change s*2-2 ≤ h at hc
      have hcc : s*2-2 ≤ h-1+1 := by omega
      have hk : 1 ≤ k := by omega
      simpa [correlatedTemplateAt, forwardTemplateAt, hsize, hc, hcc, hk, projectedRight,
        continuesRegular, LocalBlock.shape, loss, F] using
          tangent_model F hn (by omega) (by omega) hc
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change (s*2-2)+2 ≤ k+2 at hd
      change 2 ≤ h+1 at hc
      have hr₂ : (s*2-3)+2 ≤ k+2 := by omega
      simpa [correlatedTemplateAt, reverseTemplateAt, hsize, hr₂, hc, projectedRight,
        continuesRegular, LocalBlock.shape, R] using cone_model R hn (by omega) hc
          (child := reverseTemplateAt K (k+2) (h-1) .cone s)
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change 2+2 ≤ k+2 at hd
      change s*2-2 ≤ h+1 at hc
      have hk : 1 ≤ k := by omega
      simpa [correlatedTemplateAt, forwardTemplateAt, hsize, hc, hk, projectedRight,
        continuesRegular, LocalBlock.shape, F] using cone_model F hn (by omega) hc
          (child := forwardTemplateAt K (k+2) (h-1) .cone s)
    · obtain ⟨hd,hc⟩ := hs
      simp only [LocalBlock.shape, Nat.mul_comm 2 s] at hd hc
      change (s*2-2)+2 ≤ k+2 at hd
      have hr₂ : (s*2-3)+2 ≤ k+2 := by omega
      have hm : 0 < h+1-2 := by omega
      have hpos : 1 < h := by omega
      simpa [correlatedTemplateAt, reverseTemplateAt, hsize, hr₂, hm, hpos, projectedRight,
        continuesRegular, LocalBlock.shape, loss, R] using
          enhanced_model R hn (PairFamily.reverse (by omega : 2 ≤ s)) (by omega) (by omega)
            (reverseDirections hm) (reverseDirections_injective hm)
            (child := reverseTemplateAt K (k+2) (h-1) .cone s)
    · exact False.elim hs

end
end BDD.GeneralDegree.Multiway
