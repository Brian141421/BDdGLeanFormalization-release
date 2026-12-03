module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ProxyPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryPaired
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PacketData.PilotRouting
import Mathlib.Tactic

open Module Set exteriorPower PureCone

namespace BDD.GeneralDegree.CubicAlternative

open FixedRectangular Multiway PacketData

@[expose] public section

universe u

variable {K H : Type u} [Field K] [Infinite K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

omit [Infinite K] [FiniteDimensional K H] in
private theorem pair_in_proxy (v : Fin 3 → H) (u : H) :
    RightKind.paired.piece (K := K) 2 (Fin.snoc v u) ≤
      wedgePiece (Submodule.span K (range v)) 2 := by
  have contain (offset : Bool) :
      Submodule.span K (range ((Fin.snoc v u : Fin 4 → H) ∘ RightKind.paired.rows 2 offset)) ≤
        Submodule.span K (range v) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    let j := RightKind.paired.rows 2 offset i
    have hj : j.val < 3 := by
      fin_cases i <;> cases offset <;> decide
    refine ⟨⟨j.val,hj⟩,?_⟩
    have eq : (⟨j.val,hj⟩ : Fin 3).castSucc = j := Fin.ext rfl
    change v _ = (Fin.snoc v u : Fin 4 → H) j
    calc
      v ⟨j.val,hj⟩ = (Fin.snoc v u : Fin 4 → H) (⟨j.val,hj⟩ : Fin 3).castSucc := by
        rw [Fin.snoc_castSucc]
      _ = _ := congrArg (Fin.snoc v u : Fin 4 → H) eq
  exact sup_le (wedge_cubic_mono (contain false)) (wedge_cubic_mono (contain true))

/-- Ordinary cubic tangent proxies supply actual full paired frames and
retain the sum of the exact paired dimensions. -/
theorem direct_paired_right_of_proxy {t c m beta : ℕ} (hn : 6 ≤ finrank K H)
    (hp : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) (t+m) c 0
      (ordinaryCubicNominal (finrank K H) (t+m) c 0))
    (hr : (finrank K H).choose 3 ≤
      ordinaryCubicNominal (finrank K H) t c 0 + m*(2*(finrank K H-2)-1) + beta) :
    ∃ f : PairedMixed.Frames H 1 t beta c m,
      (finrank K H).choose 3 ≤ finrank K (PairedMixed.right (K := K) f) := by
  let I := ProxySlot t c m
  obtain ⟨v,hv,_,hind⟩ := cubic_proxy_frames (J := Fin 0) hn hp
    (Fin.elim0) (fun j => j.elim0) (fun j => j.elim0)
  choose u hu using fun i : Fin m =>
    exists_linearIndependent_snoc_of_lt_finrank (hv (.inr (.inr i)))
      (show 3 < finrank K H by omega)
  let p (i : Fin m) : Fin 4 → H := Fin.snoc (v (.inr (.inr i))) (u i)
  let S : I → Submodule K (⋀[K]^3 H)
    | .inl i => wedgePiece (Submodule.span K (range (v (.inl i)))) 2
    | .inr (.inl i) => wedgePiece (Submodule.span K (range (v (.inr (.inl i))))) 2
    | .inr (.inr i) => RightKind.paired.piece 2 (p i)
  have compare (i : I) : S i ≤ wedgePiece (Submodule.span K (range (v i))) 2 := by
    rcases i with i|i|i
    · exact le_rfl
    · exact le_rfl
    · exact pair_in_proxy _ _
  have dim (i : I) : finrank K (S i) = match i with
      | .inl _ => 3*finrank K H-8
      | .inr (.inl _) => finrank K H-2
      | .inr (.inr _) => 2*(finrank K H-2)-1 := by
    have hvd := (finrank_span_eq_card (hv i)).trans (Fintype.card_fin _)
    rcases i with i|i|i
    · exact CubicPiece.finrank_space .tangent _ hvd hn
    · exact CubicPiece.finrank_space .cone _ hvd hn
    · exact RightKind.paired.piece_dimension 2 (p i) (hu i) (by omega)
  let Q := ⨆ i, S i
  have rank : finrank K Q =
      ordinaryCubicNominal (finrank K H) t c 0 + m*(2*(finrank K H-2)-1) := by
    rw [finrank_iSup_of_indep S (hind.mono compare)]
    simp only [dim,ordinaryCubicNominal]
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_zero,Nat.add_zero]
    ac_rfl
  obtain ⟨W,hW,hw⟩ := radial_padding (by omega : 3 ≤ finrank K H) Q beta
  rw [exteriorPower.finrank_eq,rank,min_eq_left hr] at hw
  choose wf hwf using fun i => HyperplaneStep.frame_of_plane (hW i)
  let f : PairedMixed.Frames H 1 t beta c m
    | .inl i => v (.inl i)
    | .inr (.inl i) => wf i
    | .inr (.inr (.inl i)) => v (.inr (.inl i))
    | .inr (.inr (.inr i)) => p i
  refine ⟨f, ?_⟩
  have eq : PairedMixed.right (K := K) f = Q ⊔ ⨆ i, powerPiece (W i) 3 := by
    simp only [PairedMixed.right,PairedMixed.tangentSlope,HyperplaneStep.right,iSup_sum,
      HyperplaneStep.rightBlock,HyperplaneStep.slopePlane,f,hwf,Q,S]
    change (⨆ i : Fin t, S (.inl i)) ⊔ ((⨆ i : Fin beta, powerPiece (W i) 3) ⊔
      ((⨆ i : Fin c, S (.inr (.inl i))) ⊔ ⨆ j : Fin m, S (.inr (.inr j)))) =
      ((⨆ i : I, S i) ⊔ ⨆ i : Fin beta, powerPiece (W i) 3)
    change _ = (⨆ i : Fin t ⊕ (Fin c ⊕ Fin m), S i) ⊔ _
    rw [iSup_sum,iSup_sum]
    ac_rfl
  rw [eq,hw]

/-- Recompute the proxy rank budget from the actual checked paired terminal. -/
def positivePairedWithPrefixCheck (prefixOK : CubicSpecLiteral → Bool) (s : MixedState) (terminal : Terminal) (plan : PlanLiteral) : Bool :=
  match terminal with
  | .paired beta m c =>
    let n := s.degree+s.height-1
    Terminal.pairedCore s beta m c && prefixOK ⟨n,s.tangents+m,c,0,[]⟩ &&
      decide (s.degree = 4 ∧ 0 < m ∧ 10 ≤ n ∧
        pairedCubicSpec s m c = some plan.spec ∧
        plan.rule = .prefix ∧ plan.seed = none ∧
        plan.H = n ∧ plan.t = s.tangents+m ∧ plan.used = plan.spec.nominal ∧
        Nat.fast_choose n 3 ≤ plan.spec.nominal+beta)
  | _ => false

omit [Infinite K] [FiniteDimensional K H] in
theorem positive_paired_with_prefix_sound [CharZero K] (hc : BDD.Computations.ComputeOK)
    {prefixOK : CubicSpecLiteral → Bool}
    (proof : ∀ z, prefixOK z = true → OrdinaryCubicIndependent K z.n z.a z.c z.b)
    {s : MixedState} {t : Terminal} {p : PlanLiteral}
    (checked : positivePairedWithPrefixCheck prefixOK s t p = true) : CorrelatedAchieves K s := by
  cases t with
  | paired beta m c =>
    have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    simp only [positivePairedWithPrefixCheck,Bool.and_eq_true,decide_eq_true_eq,
      ← Nat.choose_eq_fast_choose] at checked
    obtain ⟨⟨core,proxy⟩,hd,hm,_,spec,_,_,_,_,_,budget⟩ := checked
    obtain ⟨hb,_,hv,hq,_,_,_⟩ := Terminal.pairedCore_facts core
    let n := s.degree+s.height-1
    let V := ExteriorSquare.Coord K n
    have nd : finrank K V = n := ExteriorSquare.finrank_coord K _
    have dim : n = 3+s.height := by dsimp [n]; omega
    have cap : capacity (s.degree-1) s.height = n.choose 3 := by
      simp only [hd,capacity,dim]
    have budget' : n.choose 3 ≤ ordinaryCubicNominal n s.tangents c 0 +
        m*(2*(n-2)-1)+beta := by
      have he : p.spec = ⟨n,s.tangents,c,0,[⟨.absorb,2*s.height+1,m,1,[]⟩]⟩ := by
        apply Option.some.inj
        simpa [pairedCubicSpec,hd,show m ≠ 0 by omega,n] using spec.symm
      rw [he] at budget
      have er : 2*(n-2)-1 = 2*s.height+1 := by omega
      simpa [CubicSpecLiteral.nominal,ordinaryCubicNominal,er] using budget
    have hp := proof _ proxy
    have hright := direct_paired_right_of_proxy (H := V) (t := s.tangents) (m := m)
      (by rw [nd]; omega) (by rw [nd]; exact hp) (by rw [nd]; exact budget')
    have ha : s.degree-3 = 1 := by omega
    have witnessed : ∃ f : PairedMixed.Frames V (s.degree-3) s.tangents beta c m,
        capacity (s.degree-1) s.height ≤ finrank K (PairedMixed.right (K := K) f) := by
      rw [ha]
      obtain ⟨f,hf⟩ := hright
      refine ⟨f,?_⟩
      have eq := congrArg (fun x : ℕ => x.choose 3) nd
      exact (cap.trans eq.symm).le.trans hf
    have fill := Terminal.pairedCore_fills_of_actual_right core
      ((BDD.Computations.cubic_and_pure_cone_of_computations (K := K) hc).2 _ _ hq) witnessed
    apply (correlatedAchieves_iff_fixed K (by rw [hb]; rfl)).mpr
    apply (fixedAchieves_iff_ordinary K hb hv).mpr
    exact OrdinaryMixedFills.achieves hb fill
  | cone | square | funnel4 | groupedSquare => contradiction

def positivePairedDirectCheck (s : MixedState) (terminal : Terminal) (plan : PlanLiteral) : Bool :=
  (decide (plan.base = .absorb ∧ plan.child = none)) &&
    positivePairedWithPrefixCheck
      (fun z => decide (z.b = 0 ∧ 10 ≤ z.n ∧ (z.a+z.c)*(3*z.n-8) ≤ Nat.fast_choose z.n 3))
      s terminal plan

omit [Infinite K] [FiniteDimensional K H] in
theorem positive_paired_direct_sound [CharZero K] (hc : BDD.Computations.ComputeOK)
    {s : MixedState} {t : Terminal} {p : PlanLiteral}
    (checked : positivePairedDirectCheck s t p = true) : CorrelatedAchieves K s := by
  apply positive_paired_with_prefix_sound hc _ (Bool.and_eq_true_iff.mp checked).2
  intro z hz
  simp only [decide_eq_true_eq,← Nat.choose_eq_fast_choose] at hz
  have rank := ordinary_cubic_prefix_of_computations (K := K) hc hz.2.1 hz.2.2 (b := 0) (Or.inl rfl)
  rwa [hz.1]


end
end BDD.GeneralDegree.CubicAlternative
