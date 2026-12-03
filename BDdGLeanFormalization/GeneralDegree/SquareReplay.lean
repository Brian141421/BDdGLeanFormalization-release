module

public import BDdGLeanFormalization.GeneralDegree.SquareTerminal
public import BDdGLeanFormalization.GeneralDegree.Replay
public import BDdGLeanFormalization.ExteriorDuality
import Mathlib.Tactic

/-! # The geometric rule for an ordinary square terminal -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree

@[expose] public section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Filling by the actual ordinary tangent and cone subspaces in degree `q`. -/
def OrdinaryMixedFills (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (q a b : ℕ) : Prop :=
  ∃ T : Fin a → Submodule K V, ∃ C : Fin b → Submodule K V,
    (∀ i, finrank K (T i) = q) ∧ (∀ j, finrank K (C j) = q-1) ∧
    (⨆ i, degreeFiltration (T i) q (q-1)) ⊔
      (⨆ j, degreeFiltration (C j) q (q-1)) = ⊤

private theorem square_dual_filling {a b : ℕ} (ha : a ≤ 1)
    (hn : 3 ≤ finrank K V-2*a) (hne : finrank K V-2*a ≠ 4)
    (hb : 3*b = (finrank K V-2*a).choose 2) :
    ∃ T : Fin a → Submodule K V, ∃ P : List (Plane K V),
      (∀ i, finrank K (T i) = 2) ∧ P.length = b ∧
      (⨆ i, wedgePiece (T i) 1) ⊔ spanPlanes P = ⊤ := by
  have he : a = 0 ∨ a = 1 := by omega
  rcases he with rfl | rfl
  · simp only [mul_zero, Nat.sub_zero] at hn hne hb
    obtain ⟨l,hl,hr⟩ := (square_interpolation hn b).2
    have htop : spanPlanes l = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [exteriorPower.finrank_eq]
      simpa [hne, hb] using hr
    exact ⟨Fin.elim0, l, (fun i => Fin.elim0 i), hl, by rw [iSup_of_empty, bot_sup_eq, htop]⟩
  · let basis := finBasis K V
    let e : Fin 2 ↪ Fin (finrank K V) := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    let f := basis ∘ e
    let U := Submodule.span K (Set.range f)
    have hU : finrank K U = 2 := by
      rw [show U = _ from rfl, finrank_span_eq_card (basis.linearIndependent.comp e e.injective),
        Fintype.card_fin]
    have hQ : finrank K (V ⧸ U) = finrank K V-2 := by
      have h := U.finrank_quotient_add_finrank
      omega
    obtain ⟨l,hl,htop⟩ := square_filling_with_tangent U hU b
      (by simpa [hQ] using hn) (by simpa [hQ] using hne) (by simpa [hQ] using hb)
    exact ⟨fun _ => U, l, fun _ => hU, hl, by rw [iSup_unique, htop]⟩

/-- The ordinary square endpoint fills in arbitrary characteristic. Duality
sends three-plane square spans to cones and sends the optional two-plane
tangent to a tangent in the parent exterior degree. -/
theorem ordinary_square_fills {q a b : ℕ} (hq : 0 < q)
    (dim : q+2 = finrank K V) (ha : a ≤ 1)
    (hn : 3 ≤ q+2-2*a) (hne : q+2-2*a ≠ 4)
    (hb : 3*b = (q+2-2*a).choose 2) :
    OrdinaryMixedFills K V q a b := by
  have hd : finrank K (Dual K V) = q+2 := (Subspace.dual_finrank_eq (K := K) (V := V)).trans dim.symm
  obtain ⟨U,P,hU,hP,hfill⟩ := square_dual_filling (V := Dual K V) ha
    (by rwa [hd]) (by rwa [hd]) (by rwa [hd])
  let Z (j : Fin b) := P.get (Fin.cast hP.symm j)
  have hZ : spanPlanes P = ⨆ j : Fin b, powerPiece (Z j).val 2 := by
    rw [spanPlanes_eq_iSup]
    refine (finCongr hP).iSup_congr ?_
    intro i
    congr 2
  let T (i : Fin a) := (U i).dualCoannihilator
  let C (j : Fin b) := (Z j).val.dualCoannihilator
  have ht (i : Fin a) : finrank K (T i) = q := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (U i)
    rw [hU, ← dim] at h
    change 2 + finrank K (T i) = q+2 at h
    omega
  have hc (j : Fin b) : finrank K (C j) = q-1 := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (Z j).val
    rw [(Z j).property, ← dim] at h
    change 3 + finrank K (C j) = q+2 at h
    omega
  refine ⟨T,C,ht,hc,?_⟩
  have htop : finrank K (⋀[K]^(finrank K V) V) = 1 := by
    rw [exteriorPower.finrank_eq, Nat.choose_self]
  let vol := (nonempty_linearEquiv_of_finrank_eq_one (R := K) htop).some.symm
  let E := complementDuality vol dim
  have hT (i : Fin a) : (degreeFiltration (T i) q (q-1)).map E.toLinearMap =
      wedgePiece (U i) 1 := by
    rw [map_degreeFiltration_complementDuality vol dim, ht, show 2+(q-1)-q=1 by omega,
      degreeFiltration_succ, show (T i).dualAnnihilator = U i from Subspace.dualCoannihilator_dualAnnihilator_eq]
  have hC (j : Fin b) : (degreeFiltration (C j) q (q-1)).map E.toLinearMap =
      powerPiece (Z j).val 2 := by
    rw [map_degreeFiltration_complementDuality vol dim, hc, Nat.add_sub_cancel,
      degreeFiltration_self, show (C j).dualAnnihilator = (Z j).val from
        Subspace.dualCoannihilator_dualAnnihilator_eq]
  apply Submodule.map_injective_of_injective E.injective
  rw [Submodule.map_sup, Submodule.map_iSup, Submodule.map_iSup,
    iSup_congr hT, iSup_congr hC, ← hZ, hfill, Submodule.map_top, E.range]

/-- The exact ordinary square constructor in the replay checker yields a
filling witness in the stored exterior degree, for either orientation. -/
theorem Terminal.square_fills (s : MixedState) (h : Terminal.check s .square = true) :
    OrdinaryMixedFills K (ExteriorSquare.Coord K (s.degree+s.height))
      s.degree s.tangents s.cones := by
  have hs : 2 ≤ s.degree ∧ s.height = 2 ∧ s.tangents ≤ 1 ∧
      3 ≤ s.degree+2-2*s.tangents ∧ s.degree+2-2*s.tangents ≠ 4 ∧
      3*s.cones = (s.degree+2-2*s.tangents).choose 2 := by
    cases hp : s.projections with
    | none => simp [Terminal.check, hp, pure, Id.run] at h
    | some ps =>
      simp only [Terminal.check, hp, pure, Id.run] at h
      split at h
      · simp at h
      · rename_i hg
        simp [MixedState.validBudget] at hg
        simp only [Bool.and_eq_true, decide_eq_true_eq, ← Nat.choose_eq_fast_choose] at h
        omega
  exact ordinary_square_fills (by omega) (by rw [finrank_coord, hs.2.1])
    hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2

/-- The terminal at the end of a specialization path, if the path ends at
a geometric constructor. -/
def MixedPath.lastTerminal : MixedPath → Option (MixedState × Terminal)
  | .terminal s t => some (s,t)
  | .rankInput _ => none
  | .split _ _ next => next.lastTerminal

theorem MixedPath.lastTerminal_check {path : MixedPath} {registry : List MixedState}
    {s : MixedState} {tag : Terminal} (h : path.check registry = true)
    (last : path.lastTerminal = some (s,tag)) : tag.check s = true := by
  induction path with
  | terminal state t =>
    cases last
    exact h
  | rankInput state =>
    contradiction
  | split state data next ih =>
    unfold MixedPath.check at h
    split at h
    · exact ih (Bool.and_eq_true_iff.mp h).2 last
    · contradiction

theorem RootRecord.check_branches {z : RootRecord} {k : RootKey} {registry : List MixedState}
    (h : z.check k registry = true) :
    z.left.check registry = true ∧ z.right.check registry = true := by
  unfold RootRecord.check at h
  have he := (Bool.and_eq_true_iff.mp h).2
  split at he
  · exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).2, (Bool.and_eq_true_iff.mp he).2⟩
  · contradiction

end

end BDD.GeneralDegree
