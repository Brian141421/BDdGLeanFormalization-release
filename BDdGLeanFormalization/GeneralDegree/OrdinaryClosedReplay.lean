module

public import BDdGLeanFormalization.Computations
public import BDdGLeanFormalization.GeneralDegree.OrdinaryRoot
public import BDdGLeanFormalization.GeneralDegree.PairedTerminal

/-! # Sound replay for block-free records with ordinary terminals -/

namespace BDD.GeneralDegree

@[expose] public section

/-- The accepted closed fragment contains no groups and no references to extra inputs. -/
def MixedPath.ordinaryClosed : MixedPath → Bool
  | .terminal s .cone | .terminal s .square | .terminal s (.paired ..) => s.blocks.isEmpty
  | .split s _ next => s.blocks.isEmpty && next.ordinaryClosed
  | _ => false

def RootRecord.ordinaryClosedCheck (z : RootRecord) (key : RootKey) : Bool :=
  (z.split.blocks.isEmpty && z.left.ordinaryClosed && z.right.ordinaryClosed) && z.check key []

private theorem Terminal.cone_degree {s : MixedState} (checked : Terminal.check s .cone = true) :
    4 ≤ s.degree := by
  cases hp : s.projections with
  | none => simp [Terminal.check,hp,pure,Id.run] at checked
  | some ps =>
    simp only [Terminal.check,hp,pure,Id.run] at checked
    split at checked
    · simp at checked
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
      exact checked.2.2

/-- Every path in the checked closed ordinary fragment has its actual mixed rank. -/
theorem MixedPath.sound_ordinary_closed {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {path : MixedPath}
    (hs : path.ordinaryClosed = true) (hv : path.check [] = true) : OrdinaryAchieves K path.state := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hcone := (BDD.Computations.computeOK_iff.mp hc).2
  induction path with
  | terminal s t =>
    cases t with
    | cone =>
      exact (Terminal.cone_fills_of_matrix_ranks s hv (Terminal.cone_degree hv) hcone).achieves
        (List.isEmpty_iff.mp hs)
    | square => exact (Terminal.square_fills s hv).achieves (List.isEmpty_iff.mp hs)
    | paired beta m c =>
      have hi := PureCone.Archived.interpolates_of_matrix_ranks (K := K) hcone
        s.degree (s.height-1) (Terminal.check_paired hv).2.1
      exact (Terminal.paired_fills_of_interpolates hv hi).achieves (List.isEmpty_iff.mp hs)
    | funnel4 | groupedSquare => simp [MixedPath.ordinaryClosed] at hs
  | rankInput s => simp [MixedPath.ordinaryClosed] at hs
  | split s step next ih =>
    simp only [MixedPath.ordinaryClosed,Bool.and_eq_true] at hs
    cases he : step.check s with
    | none => simp [MixedPath.check,he] at hv
    | some pack =>
      obtain ⟨left,right⟩ := pack
      simp only [MixedPath.check,he,Bool.and_eq_true,decide_eq_true_eq] at hv
      exact InternalStep.sound_ordinary (List.isEmpty_iff.mp hs.1) he (hv.1 ▸ ih hs.2 hv.2)

/-- An accepted closed ordinary historical tree certifies its actual
normalized root rank under exactly the fixed computation premises. -/
theorem RootRecord.sound_ordinary_closed (K : Type*) [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {z : RootRecord} {key : RootKey}
    (hz : z.ordinaryClosedCheck key = true) : AchievesRoot K key := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  simp only [RootRecord.ordinaryClosedCheck,Bool.and_eq_true] at hz
  obtain ⟨⟨⟨hb,hl⟩,hr⟩,hv⟩ := hz
  cases he : z.split.check z.key with
  | none => simp [RootRecord.check,he] at hv
  | some pack =>
    obtain ⟨left,right⟩ := pack
    simp only [RootRecord.check,he,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hk,⟨⟨hstates,hleft⟩,hright⟩⟩ := hv
    subst key
    exact RootStep.sound_ordinary (List.isEmpty_iff.mp hb) he
      (hstates.1 ▸ MixedPath.sound_ordinary_closed hc hl hleft)
      (hstates.2 ▸ MixedPath.sound_ordinary_closed hc hr hright)

end
end BDD.GeneralDegree
