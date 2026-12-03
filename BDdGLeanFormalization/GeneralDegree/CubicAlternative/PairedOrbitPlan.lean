module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryPaired
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrbitExtensionPlan
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.PilotRouting
import Mathlib.Tactic

open Module Set exteriorPower ExteriorSquare PolynomialRank.Families PureCone

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit Multiway FixedRectangular PacketData UnitTransfer

@[expose] public section

universe u

variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- Complementary duality realizes the ordinary tangent prefix directly in the
orbit of the pre-dual tangent template. -/
theorem complementary_tangent_prefix_orbit {k t : ℕ}
    (hn : finrank K H = k+4) (f : Fin (k+2) → H) (hf : LinearIndependent K f)
    (initial : OrdinaryCubicIndependent K (k+4) t 0 0) :
    ∃ g : Fin t → H ≃ₗ[K] H, t*(3*(k+4)-8) ≤
      finrank K (orbitSum (fun _ => RightKind.tangent.piece k f) g) := by
  let e : (Fin (k+4) → K) ≃ₗ[K] Dual K H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord,Subspace.dual_finrank_eq,hn])
  have w := initial.map_equiv e
  rw [Submodule.map_bot] at w
  obtain ⟨T,C,B,hT,_,_,rank⟩ := cubicMixedRank_iff_planes.mp w
  rw [iSup_of_empty (fun i : Fin 0 => wedgePiece (C i) 2),
    iSup_of_empty (fun i : Fin 0 => powerPiece (B i) 3),sup_bot_eq,sup_bot_eq] at rank
  simp only [ordinaryCubicNominal,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at rank
  let W := Submodule.span K (range (f ∘ RightKind.tangent.rows k false))
  have hW : finrank K W = k+1 :=
    (finrank_span_eq_card (hf.comp _ (RightKind.tangent.rows k false).injective)).trans
      (Fintype.card_fin _)
  have hc (i : Fin t) : finrank K (T i).dualCoannihilator = k+1 := by
    have d := Subspace.finrank_add_finrank_dualCoannihilator_eq (T i)
    rw [hT,hn] at d
    omega
  choose g hg using fun i => exists_equiv_map_plane W (T i).dualCoannihilator
    ((hW.trans (hc i).symm))
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,finrank_self])
  let D := complementDuality vol (by omega : (k+1)+3 = finrank K H)
  refine ⟨g,?_⟩
  rw [← D.finrank_map_eq]
  change _ ≤ finrank K ↥((⨆ i : Fin t, (wedgePiece W k).map
    (exteriorPower.map (k+1) (g i).toLinearMap)).map D.toLinearMap)
  rw [Submodule.map_iSup]
  have forms (i : Fin t) : (((wedgePiece W k).map (exteriorPower.map (k+1)
      (g i).toLinearMap)).map D.toLinearMap) = wedgePiece (T i) 2 := by
    rw [RankCertificate.map_wedgePiece_equiv,hg]
    change (wedgePiece (T i).dualCoannihilator k).map (complementDuality vol _).toLinearMap = _
    rw [map_tangent_complementDuality _ _ _ (hc i),Subspace.dualCoannihilator_dualAnnihilator_eq]
  rwa [iSup_congr forms]

def pairedCounts (t m c : ℕ) : RightKind → ℕ
  | .tangent => t
  | .paired => m
  | .cone => c
  | .cofactor => 0

set_option maxHeartbeats 900000 in
/-- Extend in the original exterior degree, where the paired flag is an
actual right template. Each paired slot is moved by one automorphism. -/
theorem complementary_paired_right_of_plan [Infinite K] {a t beta c m r : ℕ}
    (hn : finrank K H = a+5)
    (initial : OrdinaryCubicIndependent K (a+5) t 0 0)
    {ops : List (RightKind × ℕ)}
    (plan : orbitExtensionPlan (fun j => j.dimension (a+1) (a+5))
      (Nat.fast_choose (a+5) (a+2)) (pairedCounts t 0 0) (t*(3*(a+5)-8)) ops =
      some (pairedCounts t m c,r))
    (budget : (a+5).choose (a+2) ≤ r+beta) :
    ∃ f : PairedMixed.Frames H a t beta c m,
      (a+5).choose (a+2) ≤ finrank K (PairedMixed.right (K := K) f) := by
  classical
  let b := finBasis K H
  let row : Fin (a+3) ↪ Fin (finrank K H) := Fin.castLEEmb (by omega)
  let v : Fin (a+3) → H := b ∘ row
  have hv : LinearIndependent K v := b.linearIndependent.comp row row.injective
  let Q : RightKind → Submodule K (⋀[K]^(a+2) H) :=
    fun j => j.piece (a+1) v
  have hd (j : RightKind) : j.dimension (a+1) (finrank K H) = finrank K (Q j) :=
    (j.piece_dimension (a+1) v hv (by omega)).symm
  have hinit := complementary_tangent_prefix_orbit (k := a+1) hn v hv initial
  obtain ⟨g,hg⟩ := hinit
  have init : ∃ f : Slot (pairedCounts t 0 0) → H ≃ₗ[K] H, t*(3*(a+5)-8) ≤
      finrank K (orbitSum (Q ∘ Sigma.fst) f) := by
    let f : Slot (pairedCounts t 0 0) → H ≃ₗ[K] H
      | ⟨.tangent,i⟩ => g i
      | ⟨.cone,i⟩ | ⟨.cofactor,i⟩ | ⟨.paired,i⟩ => i.elim0
    refine ⟨f,hg.trans (Submodule.finrank_mono ?_)⟩
    change (⨆ i : Fin t, moved (RightKind.tangent.piece (a+1) v) (g i)) ≤
      ⨆ j : Slot (pairedCounts t 0 0), moved (Q j.1) (f j)
    apply iSup_le
    intro i
    have le := le_iSup (fun j : Slot (pairedCounts t 0 0) => moved (Q j.1) (f j))
      ⟨.tangent,i⟩
    change moved (RightKind.tangent.piece (a+1) v) (g i) ≤ _ at le
    exact le
  have parsed := orbit_extension_plan_sound (p := a+2) b Q (by omega) hd
    (by simpa only [hn] using plan) init
  obtain ⟨g,hg⟩ := parsed
  let P := orbitSum (Q ∘ Sigma.fst) g
  obtain ⟨U,hU,hu⟩ := radial_padding (by omega : a+2 ≤ finrank K H) P beta
  rw [exteriorPower.finrank_eq,hn,min_eq_left (budget.trans (Nat.add_le_add_right hg beta))] at hu
  choose u hu' using fun i => HyperplaneStep.frame_of_plane (hU i)
  let w (j : Slot (pairedCounts t m c)) : Fin (a+3) → H := g j ∘ v
  let f : PairedMixed.Frames H a t beta c m
    | .inl i => w ⟨.tangent,i⟩ ∘ RightKind.tangent.rows (a+1) false
    | .inr (.inl i) => u i
    | .inr (.inr (.inl i)) => w ⟨.cone,i⟩ ∘ RightKind.cone.rows (a+1) false
    | .inr (.inr (.inr i)) => w ⟨.paired,i⟩
  let R (i : HyperplaneStep.Index beta c m) :=
    HyperplaneStep.rightBlock (K := K) (fun j => f (.inr j)) i
  refine ⟨f,hu.ge.trans (Submodule.finrank_mono (sup_le ?_ ?_))⟩
  · apply iSup_le
    rintro ⟨j,i⟩
    change ((Q j).map (exteriorPower.map (a+2) (g ⟨j,i⟩).toLinearMap)) ≤ _
    rw [show Q j = j.piece (a+1) v from rfl,RightKind.piece_map]
    cases j with
    | tangent =>
      exact (le_iSup (fun i => wedgePiece (PairedMixed.tangentSlope (K := K) f i) (a+1))
        i).trans le_sup_left
    | cofactor => exact i.elim0
    | cone => exact (le_iSup R (.inr (.inl i))).trans le_sup_right
    | paired => exact (le_iSup R (.inr (.inr i))).trans le_sup_right
  · apply iSup_le
    intro i
    have rhs := le_iSup R (.inl i)
    change powerPiece (Submodule.span K (range (u i))) (a+2) ≤ _ at rhs
    rw [hu'] at rhs
    exact rhs.trans le_sup_right

/-- Decode only the three actual paired labels. Recorded intermediate ranks
are unnecessary because the interpreter recomputes them. -/
def pairedPlanOps : List (List ℕ) → Option (List (RightKind × ℕ))
  | [] => some []
  | [0,count] :: rest => (pairedPlanOps rest).map ((.paired,count) :: ·)
  | [1,count] :: rest => (pairedPlanOps rest).map ((.cone,count) :: ·)
  | _ => none

def complementaryPairedPlanCheck (s : MixedState) (terminal : Terminal) (p : PlanLiteral) : Bool :=
  match terminal with
  | .paired beta m c =>
    let k := s.degree-2
    let n := s.degree+2
    let R := s.tangents*(3*n-8)
    Terminal.pairedCore s beta m c &&
      decide (s.height = 3 ∧ 4 < s.degree ∧ 10 ≤ n ∧ 0 < m ∧
        p.rule = .orbitExtension ∧ p.seed = none ∧ p.child = none ∧
        pairedCubicSpec s m c = some p.spec ∧ p.H = n ∧ p.t = s.tangents ∧
        R ≤ Nat.fast_choose n 3 ∧ Nat.fast_choose n (k+1) ≤ p.spec.nominal+beta) &&
      (pairedPlanOps p.extension).any fun ops =>
        decide (orbitExtensionPlan (fun j => j.dimension k n) (Nat.fast_choose n (k+1))
          (pairedCounts s.tangents 0 0) R ops = some (pairedCounts s.tangents m c,p.spec.nominal))
  | _ => false

theorem complementary_paired_plan_sound {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) {s : MixedState} {terminal : Terminal} {p : PlanLiteral}
    (checked : complementaryPairedPlanCheck s terminal p = true) :
    CorrelatedAchieves K s := by
  cases terminal with
  | paired beta m c =>
    have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    cases hops : pairedPlanOps p.extension with
    | none => simp [complementaryPairedPlanCheck,hops] at checked
    | some ops =>
      simp only [complementaryPairedPlanCheck,hops,Option.any,Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨⟨core,hh,hq,hn,_,_,_,_,_,_,_,room,budget⟩,plan⟩ := checked
      let a := s.degree-3
      let H := Coord K (s.degree+s.height-1)
      have deg : a+3 = s.degree := by dsimp [a]; omega
      have dim : a+5 = s.degree+2 := by omega
      have kEq : a+1 = s.degree-2 := by omega
      have hd : finrank K H = a+5 := by rw [finrank_coord,hh]; omega
      have he : capacity (s.degree-1) s.height = (a+5).choose (a+2) := by
        rw [capacity,hh,← deg]
        congr 1
      have pref : OrdinaryCubicIndependent K (a+5) s.tangents 0 0 := by
        apply ordinary_cubic_prefix_of_computations hc (by omega) _ (Or.inl rfl)
        simpa [dim,Nat.choose_eq_fast_choose] using room
      have plan' : orbitExtensionPlan (fun j => j.dimension (a+1) (a+5))
          (Nat.fast_choose (a+5) (a+2)) (pairedCounts s.tangents 0 0)
          (s.tangents*(3*(a+5)-8)) ops = some (pairedCounts s.tangents m c,p.spec.nominal) := by
        simpa only [kEq,dim,show a+2 = s.degree-2+1 by omega] using plan
      have rwit := complementary_paired_right_of_plan (K := K) (H := H) hd pref plan'
        (by simpa only [kEq,dim,show a+2 = s.degree-2+1 by omega,Nat.choose_eq_fast_choose] using budget)
      rw [← he] at rwit
      obtain ⟨hb,_,hv,hq',_,_,_⟩ := Terminal.pairedCore_facts core
      have fill := Terminal.pairedCore_fills_of_actual_right core
        ((BDD.Computations.cubic_and_pure_cone_of_computations (K := K) hc).2 _ _ hq') rwit
      apply (correlatedAchieves_iff_fixed K (by rw [hb]; rfl)).mpr
      exact (fixedAchieves_iff_ordinary K hb hv).mpr (OrdinaryMixedFills.achieves hb fill)
  | cone | square | funnel4 | groupedSquare => contradiction

end
end BDD.GeneralDegree.CubicAlternative
