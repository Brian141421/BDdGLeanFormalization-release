module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.QuarticRootSoundness
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.ConeSoundness
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.PilotEndpoints
import Mathlib.Tactic

/-! # Replay of the original checked quartic pilot paths -/

open Module
namespace BDD.GeneralDegree.SmallBlocks.Pilots

@[expose] public section

/-- The only internal stages used in the supplied FIVE/TWO pilot paths. -/
def ReplayStage (s : MixedState) : Prop :=
  (s.degree = 4 ∧ 6 ≤ s.height ∧ s.tag = .enhanced ∧ s.dual = false) ∨
  (s.degree = 4 ∧ 5 ≤ s.height ∧ s.tag = .cone ∧ s.dual = false) ∨
  (8 ≤ s.degree ∧ s.height = 3 ∧ s.tag = .tangent ∧ s.dual = true)

instance (s : MixedState) : Decidable (ReplayStage s) := by
  unfold ReplayStage
  infer_instance

theorem replay_internal {K : Type*} [Field K] [CharZero K] {s child : MixedState}
    {step : InternalStep} {right : RightSystem} {u v : ℕ}
    (hs : ReplayStage s) (hb : s.blocks = blocks u v)
    (checked : step.check s = some (child,right)) (w : SmallAchieves K child) :
    SmallAchieves K s := by
  rcases hs with ⟨hq,hh,ht,hd⟩ | ⟨hq,hh,ht,hd⟩ | ⟨hq,hh,ht,hd⟩
  · exact step.sound_small_quartic_enhanced hq hh ht hd hb checked w
  · exact step.sound_small_quartic_cone hq hh ht hd hb checked w
  · exact step.sound_small_quartic_dual_tangent hq hh ht hd hb checked w

/-- Each split has the stated labelled blocks and a supported local stage. -/
def SupportedPath (u v : ℕ) : MixedPath → Prop
  | .terminal .. => True
  | .rankInput _ => False
  | .split s _ p => ReplayStage s ∧ s.blocks = blocks u v ∧ SupportedPath u v p

instance supportedPathDecidable (u v : ℕ) : (p : MixedPath) → Decidable (SupportedPath u v p)
  | .terminal .. => isTrue trivial
  | .rankInput _ => isFalse id
  | .split s _ p =>
    letI := supportedPathDecidable u v p
    inferInstanceAs (Decidable (ReplayStage s ∧ s.blocks = blocks u v ∧ SupportedPath u v p))

theorem replay_path {K : Type*} [Field K] [CharZero K] {u v : ℕ} {p : MixedPath}
    (hs : SupportedPath u v p) (checked : p.check [] = true) (w : SmallAchieves K (endpoint p)) :
    SmallAchieves K p.state := by
  induction p with
  | terminal => exact w
  | rankInput => exact hs.elim
  | split s step next ih =>
    obtain ⟨hs,hb,hn⟩ := hs
    cases he : step.check s with
    | none => simp [MixedPath.check, he] at checked
    | some pair =>
      obtain ⟨left,right⟩ := pair
      simp only [MixedPath.check, he, Bool.and_eq_true, decide_eq_true_eq] at checked
      exact replay_internal hs hb he (checked.1 ▸ ih hn checked.2 w)

theorem replay_root {K : Type*} [Field K] [CharZero K] {d r u v : ℕ} {z : RootRecord}
    (hk : z.key = ⟨4,d,r⟩) (hd : 8 ≤ d) (hs : z.split.swap = false) (hb : z.split.blocks = blocks u v)
    (left : SupportedPath u v z.left) (right : SupportedPath u v z.right)
    (checked : z.check z.key [] = true)
    (hl : SmallAchieves K (endpoint z.left)) (hr : SmallAchieves K (endpoint z.right)) :
    AchievesRoot K ⟨4,d,r⟩ := by
  cases he : z.split.check z.key with
  | none => simp [RootRecord.check,he] at checked
  | some pair =>
    obtain ⟨l,r'⟩ := pair
    simp only [RootRecord.check, he, Bool.and_eq_true, decide_eq_true_eq, true_and] at checked
    obtain ⟨⟨⟨el,er⟩,hlcheck⟩,hrcheck⟩ := checked
    rw [hk] at he
    exact z.split.sound_small_quartic hd hs hb he
      (el ▸ replay_path left hlcheck hl) (er ▸ replay_path right hrcheck hr)

end
end BDD.GeneralDegree.SmallBlocks.Pilots
