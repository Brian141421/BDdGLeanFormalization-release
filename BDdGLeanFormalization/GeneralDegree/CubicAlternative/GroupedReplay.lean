module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SquareTemplates
public import BDdGLeanFormalization.GeneralDegree.Multiway.ReplayPaths
public import BDdGLeanFormalization.GeneralDegree.Multiway.SupportFacts
public import BDdGLeanFormalization.GeneralDegree.Multiway.GroupedData
public import BDdGLeanFormalization.GeneralDegree.Multiway.StrictPaths
import Mathlib.Tactic
import all Mathlib.Data.List.Sort

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree

open CubicAlternative FixedRectangular SmallBlocks UnitTransfer Multiway

@[expose] public section

private theorem seed_le_of_cost (K : Type*) [Field K] (kind : SquareKind)
    {n : ℕ} (hn : 11 ≤ n) (hcost : kind.cost+1 ≤ n) :
    finrank K (kind.seed K) ≤ n := by
  cases kind with
  | four =>
    change finrank K ((Fin 4 → K) × K) ≤ n
    simp only [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,Fintype.card_fin]
    omega
  | five =>
    change finrank K (Fin 7 → K) ≤ n
    simp only [Module.finrank_pi,Fintype.card_fin]
    omega
  | two =>
    change finrank K (Fin 9 → K) ≤ n
    simp only [Module.finrank_pi,Fintype.card_fin]
    omega
  | multi s =>
    change finrank K ((Ax s → K) × K) ≤ n
    simp only [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,Ax,Fintype.card_fin]
    change 2*s+1 ≤ n at hcost
    omega

set_option maxHeartbeats 1500000 in
/-- Soundness of the original grouped-square terminal in the full supported
correlated scope. Each actual marked copy keeps its original orbit label. -/
theorem Terminal.groupedSquare_correlated_achieves {K : Type*} [Field K] [CharZero K]
    {s : MixedState} {allocation : List ℕ}
    (hs : s.correlatedSupported = true)
    (hg : s.blocks.all (fun x => x.block.groupedCorrelated) = true)
    (hc : Terminal.check s (.groupedSquare allocation) = true) :
    CorrelatedAchieves K s := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨ps,hps,hv,hd,hh,ht,ha,hfill,hpack⟩ := grouped_terminal_facts hc
  have hdeg := (budget_facts hv).1
  obtain ⟨q,h,a,b,bs,tag,dual,off⟩ := s
  change h = 2 at hh
  change tag = .cone at ht
  change dual = true at hd
  change 2 ≤ q at hdeg
  subst h tag dual
  obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
  let q := k+2
  let n := q+2-2*a
  let m := n-6
  let H := Coord K (q+2)
  have hH : finrank K H = k+2+2 := finrank_coord K _
  obtain ⟨hlen,hn,hA,h₁,h₂⟩ := checked_square_allocation hpack
  change 11 ≤ n at hn
  change a ≤ 1 at ha
  let A (i : Fin bs.length) := allocation.get (Fin.cast hlen.symm i)
  let G := FirstLayer bs A
  let J := SecondLayer bs A
  let E : G ⊕ J ≃ BlockSlots bs := layerSlots A hA
  have hgroup (i : Fin bs.length) : (bs.get i).block.groupedSquareSupported = true := by
    have hb := List.all_eq_true.mp hg _ (bs.get_mem i)
    generalize he : (bs.get i).block = label at hb ⊢
    cases label <;> first | rfl | contradiction
  let f (i : G) := groupedKind (bs.get i.1).block (hgroup i.1)
  let g (i : J) := groupedKind (bs.get i.1).block (hgroup i.1)
  let load₀ := ∑ i : G, (f i).cost
  let load₁ := ∑ i : J, (g i).cost
  have hload₀ : load₀+8 ≤ n := by simpa only [load₀,f,groupedKind_cost] using h₁
  have hload₁ : load₁+5 ≤ n := by simpa only [load₁,g,groupedKind_cost] using h₂
  let z₀ := m-load₀
  let z₁ := m+3-load₁
  have hroom : m+6 = n := by dsimp [m]; omega
  have hd₀ : load₀+z₀ = m := by dsimp [z₀,m]; omega
  have hd₁ : load₁+z₁ = m+3 := by dsimp [z₁,m]; omega
  have hcap : 3*(b+Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g)) = (m+6).choose 2 := by
    change 3*(b+layerLoad bs) = n.choose 2 at hfill
    have he := card_planes_add_layers A hA hgroup
    change Fintype.card (PlaneCount f)+Fintype.card (PlaneCount g) = _ at he
    rw [hroom,Nat.add_assoc,he]
    exact hfill
  have hdim : finrank K H = m+6+2*a := by
    rw [hH,hroom]
    dsimp [n,q] at *
    omega
  have hseed (i : G ⊕ J) : finrank K ((i.elim f g).seed K) ≤ m+6 := by
    apply seed_le_of_cost K _ (by omega)
    rcases i with i|i
    · change (f i).cost+1 ≤ m+6
      have he : (f i).cost ≤ load₀ :=
        Finset.single_le_sum (f := fun j => (f j).cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · change (g i).cost+1 ≤ m+6
      have he : (g i).cost ≤ load₁ :=
        Finset.single_le_sum (f := fun j => (g j).cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  choose e he using fun i => seed_embedding (W := H) (i.elim f g) ((hseed i).trans (by omega))
  have h₀ : 2 ≤ z₀ := by dsimp [z₀,m]; omega
  have h₁' : 2 ≤ z₁ := by dsimp [z₁,m]; omega
  obtain ⟨T,C,σ,hT,hσ⟩ := packed_square_with_optional_tangent f g (by dsimp [m]; omega) h₀ h₁'
    hd₀ hd₁ hcap ha hdim hseed e he
  let W (i : G ⊕ J) (j : Fin (i.elim f g).count) :=
    (squareKindPlanes K (i.elim f g) j).map (e i)
  have hW (i : G ⊕ J) (j : Fin (i.elim f g).count) : finrank K (W i j) = 3 :=
    (Submodule.equivMapOfInjective _ (he i) _).finrank_eq.symm.trans
      (squareKindPlanes_dim _ _)
  have wf := square_dual_witness hH (fun i : G ⊕ J => Fin (i.elim f g).count) W hW
    T (fun i => (C i).val) hT (fun i => (C i).property) σ hσ
  have hmodels (i : G ⊕ J) : OrbitRelated (H := Dual K H) (V := H) (p := k+2)
      (⨆ j, wedgePiece (W i j).dualAnnihilator (k+1))
      (correlatedTemplateAt K (k+2) 2 .cone true (bs.get (E i).1).block) := by
    have hroom' : 11 ≤ k+2+2 := by dsimp [n,q] at hn; omega
    have hv' (j : Fin bs.length) : (bs.get j).block.valid = true :=
      (correlated_supported_item hs (bs.get_mem j)).2.1
    rcases i with i|i
    · exact packed_kind_cone_orbit hH hroom' _ (hgroup i.1) (hv' i.1)
        ((hseed (.inl i)).trans (by omega)) _ (he (.inl i))
    · exact packed_kind_cone_orbit hH hroom' _ (hgroup i.1) (hv' i.1)
        ((hseed (.inr i)).trans (by omega)) _ (he (.inr i))
  let d : Dual K H ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
  have w' := wf.transport_retemplate d (fun i => (hmodels i).symm)
  refine ⟨ps,hps,hv,hs,?_⟩
  let targ := min (capacity (k+2) 2) (nominal ⟨k+2,2,a,b,bs,.cone,true,off⟩ ps)
  have w'' : MixedOrbitWitness (k+1) a b targ
      (fun z : G ⊕ J => correlatedTemplateAt K (k+2) 2 .cone true (bs.get (E z).1).block) := by
    obtain ⟨t,c,δ,ht,hc,hr⟩ := w'
    exact ⟨t,c,δ,ht,hc,(min_le_left ..).trans hr⟩
  apply mixedWitness_extend_slots E.toEmbedding ?_ w''
  intro z
  exact ⟨LinearEquiv.refl K _, by simp [changeDegree]⟩

/-- Scope of rectangular paths including heterogeneous marked square leaves. -/
def MixedPath.correlatedFullRectClosed : MixedPath → Bool
  | .split s _ next => s.correlatedSupported && next.correlatedFullRectClosed
  | .terminal s (.groupedSquare _) =>
    s.correlatedSupported && s.blocks.all (fun b => b.block.groupedCorrelated)
  | .terminal s t => correlatedRectClosed (.terminal s t)
  | .rankInput _ => false

theorem MixedPath.sound_correlated_full_rectangular_closed {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {p : MixedPath}
    (hscope : p.correlatedFullRectClosed = true) (hchecked : p.check [] = true) :
    CorrelatedAchieves K p.state := by
  induction p with
  | rankInput _ => contradiction
  | terminal s t =>
    cases t with
    | groupedSquare a =>
      obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp hscope
      exact Terminal.groupedSquare_correlated_achieves hs hg hchecked
    | cone | square | funnel4 | paired =>
      exact MixedPath.sound_correlated_rectangular_closed hc hscope hchecked
  | split s step next ih =>
    obtain ⟨hs,hn⟩ := Bool.and_eq_true_iff.mp hscope
    cases he : step.check s with
    | none => simp [MixedPath.check,he] at hchecked
    | some result =>
      obtain ⟨child,right⟩ := result
      simp only [MixedPath.check,he,Bool.and_eq_true,decide_eq_true_eq] at hchecked
      exact InternalStep.sound_correlated_rectangular hs he (hchecked.1 ▸ ih hn hchecked.2)

namespace Multiway.Pilots

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem allGrouped_supported_and_checked :
    (allGrouped.all fun x => x.1.correlatedSupported &&
      x.1.blocks.all (fun b => b.block.groupedCorrelated) &&
      Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

theorem allGrouped_achieves {K : Type*} [Field K] [CharZero K]
    {x : MixedState × List ℕ} (hx : x ∈ allGrouped) : CorrelatedAchieves K x.1 := by
  obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allGrouped_supported_and_checked x hx)
  exact Terminal.groupedSquare_correlated_achieves (Bool.and_eq_true_iff.mp h).1
    (Bool.and_eq_true_iff.mp h).2 ht

theorem grouped36Mixed_achieves {K : Type*} [Field K] [CharZero K] :
    CorrelatedAchieves K grouped36Mixed :=
  Terminal.groupedSquare_correlated_achieves (by decide +kernel) (by decide +kernel) grouped36_checked

theorem synthetic_multi_3_T_true_achieves {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) : CorrelatedAchieves K synthetic_multi_3_T_true.state :=
  MixedPath.sound_correlated_full_rectangular_closed hc (by decide +kernel) synthetic_multi_3_T_true_checked

end Multiway.Pilots

end
end BDD.GeneralDegree
