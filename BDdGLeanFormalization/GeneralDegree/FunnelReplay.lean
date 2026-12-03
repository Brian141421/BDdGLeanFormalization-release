module

public import BDdGLeanFormalization.GeneralDegree.Funnel4

/-! # Replay of block-free specialization trees with funnel terminals -/

namespace BDD.GeneralDegree

@[expose] public section

theorem Terminal.funnel4_achieves_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s : MixedState}
    (checked : Terminal.check s .funnel4 = true) : OrdinaryAchieves K s := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hi (h : ℕ) : PureCone.Interpolates K 4 h :=
    PureCone.Archived.interpolates_of_matrix_ranks (BDD.Computations.computeOK_iff.mp hc).2 4 h le_rfl
  have hs : s.blocks=[] ∧ s.degree=4 ∧ s.offset=0 ∧ 374 ≤ s.height ∧
      Funnel4.Balanced s.height s.tangents s.cones ∧
      7*capacity 4 s.height ≤ 8*s.cones*(s.height+1)^2 := by
    cases hp : s.projections with
    | none => simp [Terminal.check,hp,pure,Id.run] at checked
    | some ps =>
      simp only [Terminal.check,hp,pure,Id.run] at checked
      split at checked
      · simp at checked
      · rename_i hg
        have hv : s.validBudget ps = true ∧ s.offset = 0 := by simpa using hg
        simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
        have hb := List.isEmpty_iff.mp checked.1
        have hz : ps = [] := by
          simpa [MixedState.projections,hb] using hp.symm
        have bal := hv.1
        rw [hz] at bal
        simp only [MixedState.validBudget,List.map_nil,List.sum_nil,Nat.add_zero,
          Bool.and_eq_true,decide_eq_true_eq,replayCapacity_eq,hv.2,Int.add_zero] at bal
        refine ⟨hb,checked.2.1,hv.2,checked.2.2.1,?_,?_⟩
        · have h := bal.2.2.2
          rw [checked.2.1] at h
          simpa [Funnel4.Balanced,tangentSize] using h
        · simpa only [checked.2.1,replayCapacity_eq] using checked.2.2.2
  obtain ⟨hb,hq,he,hh,hbal,hr⟩ := hs
  have hse : s = Funnel4.state s.height s.tangents s.cones s.tag s.dual := by
    cases s
    simp_all [Funnel4.state]
  rw [hse]
  exact Funnel4.funnel4_achieves_of_interpolates hi hh hbal hr

def MixedPath.ordinaryFunnelClosed : MixedPath → Bool
  | .terminal s .cone | .terminal s .square | .terminal s (.paired ..) | .terminal s .funnel4 =>
    s.blocks.isEmpty
  | .split s _ next => s.blocks.isEmpty && next.ordinaryFunnelClosed
  | _ => false

def RootRecord.ordinaryFunnelClosedCheck (z : RootRecord) (key : RootKey) : Bool :=
  (z.split.blocks.isEmpty && z.left.ordinaryFunnelClosed && z.right.ordinaryFunnelClosed) &&
    z.check key []

theorem MixedPath.sound_ordinary_funnel_closed {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {path : MixedPath}
    (hs : path.ordinaryFunnelClosed = true) (hv : path.check [] = true) :
    OrdinaryAchieves K path.state := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  induction path with
  | terminal s t =>
    cases t with
    | cone | square | paired => exact MixedPath.sound_ordinary_closed hc (path := .terminal s _) hs hv
    | funnel4 => exact Terminal.funnel4_achieves_of_computations hc hv
    | groupedSquare => simp [MixedPath.ordinaryFunnelClosed] at hs
  | rankInput s => simp [MixedPath.ordinaryFunnelClosed] at hs
  | split s step next ih =>
    simp only [MixedPath.ordinaryFunnelClosed,Bool.and_eq_true] at hs
    cases he : step.check s with
    | none => simp [MixedPath.check,he] at hv
    | some pair =>
      obtain ⟨left,right⟩ := pair
      simp only [MixedPath.check,he,Bool.and_eq_true,decide_eq_true_eq] at hv
      exact InternalStep.sound_ordinary (List.isEmpty_iff.mp hs.1) he (hv.1 ▸ ih hs.2 hv.2)

theorem RootRecord.sound_ordinary_funnel_closed (K : Type*) [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {z : RootRecord} {key : RootKey}
    (hz : z.ordinaryFunnelClosedCheck key = true) : AchievesRoot K key := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [RootRecord.ordinaryFunnelClosedCheck,Bool.and_eq_true] at hz
  obtain ⟨⟨⟨hb,hl⟩,hr⟩,hv⟩ := hz
  cases he : z.split.check z.key with
  | none => simp [RootRecord.check,he] at hv
  | some pair =>
    obtain ⟨left,right⟩ := pair
    simp only [RootRecord.check,he,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hk,⟨⟨hstates,hleft⟩,hright⟩⟩ := hv
    subst key
    exact RootStep.sound_ordinary (List.isEmpty_iff.mp hb) he
      (hstates.1 ▸ MixedPath.sound_ordinary_funnel_closed hc hl hleft)
      (hstates.2 ▸ MixedPath.sound_ordinary_funnel_closed hc hr hright)

end
end BDD.GeneralDegree
