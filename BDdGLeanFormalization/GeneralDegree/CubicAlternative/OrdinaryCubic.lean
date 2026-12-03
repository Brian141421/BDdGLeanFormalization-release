module

public import BDdGLeanFormalization.Computations
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SquarePrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.KnownPrefix
public import BDdGLeanFormalization.GeneralDegree.CofactorPeeling
import Mathlib.Tactic

open Module Set exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open CubicPiece PolynomialRank.Families Multiway

@[expose] public section

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

private theorem split_slots {α : Type*} [CompleteLattice α] {a c b : ℕ}
    (F : Slot (count a c b) → α) :
    (⨆ j, F j) = ((⨆ i : Fin a, F ⟨.tangent,i⟩) ⊔
      (⨆ i : Fin c, F ⟨.cone,i⟩)) ⊔ (⨆ i : Fin b, F ⟨.cofactor,i⟩) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨i,j⟩
    cases i
    · exact (le_iSup (fun j : Fin a => F ⟨.tangent,j⟩) j).trans (le_sup_left.trans le_sup_left)
    · exact (le_iSup (fun j : Fin c => F ⟨.cone,j⟩) j).trans (le_sup_right.trans le_sup_left)
    · exact (le_iSup (fun j : Fin b => F ⟨.cofactor,j⟩) j).trans le_sup_right
  · exact sup_le (sup_le (iSup_le fun j => le_iSup F ⟨.tangent,j⟩)
      (iSup_le fun j => le_iSup F ⟨.cone,j⟩)) (iSup_le fun j => le_iSup F ⟨.cofactor,j⟩)

theorem full_frame_of_plane {U : Submodule K H} {d : ℕ} (hd : finrank K U = d) :
    ∃ v : Fin d → H, LinearIndependent K v ∧ Submodule.span K (range v) = U := by
  let e := finBasisOfFinrankEq K U hd
  refine ⟨U.subtype ∘ e,e.linearIndependent.map' U.subtype U.ker_subtype,?_⟩
  rw [range_comp,← Submodule.map_span,e.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem cubicMixedRank_iff_planes_with_background (Q : Submodule K (⋀[K]^3 H)) {a c b r : ℕ} :
    CubicMixedRank Q a c b r ↔
      ∃ (T : Fin a → Submodule K H) (C : Fin c → Submodule K H) (B : Fin b → Submodule K H),
        (∀ i, finrank K (T i) = 3) ∧ (∀ i, finrank K (C i) = 2) ∧
        (∀ i, finrank K (B i) = 4) ∧
        r ≤ finrank K ↥(Q ⊔ (((⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, wedgePiece (C i) 2)) ⊔
          ⨆ i, powerPiece (B i) 3)) := by
  constructor
  · rintro ⟨v,hv,hr⟩
    let W (j : Slot (count a c b)) := Submodule.span K (range (v j))
    have hd (j : Slot (count a c b)) : finrank K (W j) = j.1.size := by
      rw [finrank_span_eq_card (hv j),Fintype.card_fin]
    refine ⟨fun j => W ⟨.tangent,j⟩,fun j => W ⟨.cone,j⟩,fun j => W ⟨.cofactor,j⟩,
      fun j => hd ⟨.tangent,j⟩,fun j => hd ⟨.cone,j⟩,fun j => hd ⟨.cofactor,j⟩,?_⟩
    rw [split_slots] at hr
    exact hr
  · rintro ⟨T,C,B,hT,hC,hB,hr⟩
    let W : Slot (count a c b) → Submodule K H
      | ⟨.tangent,j⟩ => T j
      | ⟨.cone,j⟩ => C j
      | ⟨.cofactor,j⟩ => B j
    have hd (j : Slot (count a c b)) : finrank K (W j) = j.1.size := by
      rcases j with ⟨i,j⟩
      cases i
      · exact hT j
      · exact hC j
      · exact hB j
    choose v hv he using fun j => full_frame_of_plane (hd j)
    refine ⟨v,hv,?_⟩
    rw [iSup_congr (fun j => congrArg (space j.1) (he j)),split_slots]
    exact hr

theorem cubicMixedRank_iff_planes {a c b r : ℕ} :
    CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) a c b r ↔
      ∃ (T : Fin a → Submodule K H) (C : Fin c → Submodule K H) (B : Fin b → Submodule K H),
        (∀ i, finrank K (T i) = 3) ∧ (∀ i, finrank K (C i) = 2) ∧
        (∀ i, finrank K (B i) = 4) ∧
        r ≤ finrank K ↥(((⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, wedgePiece (C i) 2)) ⊔
          ⨆ i, powerPiece (B i) 3) := by
  constructor
  · intro h
    obtain ⟨T,C,B,hT,hC,hB,hr⟩ := (cubicMixedRank_iff_planes_with_background _).mp h
    rw [bot_sup_eq] at hr
    exact ⟨T,C,B,hT,hC,hB,hr⟩
  · rintro ⟨T,C,B,hT,hC,hB,hr⟩
    exact (cubicMixedRank_iff_planes_with_background _).mpr
      ⟨T,C,B,hT,hC,hB,by rw [bot_sup_eq]; exact hr⟩


def ordinaryCubicNominal (n a c b : ℕ) : ℕ := a*(3*n-8)+c*(n-2)+4*b

abbrev OrdinaryCubicIndependent (K : Type*) [Field K] (n a c b : ℕ) :=
  CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Fin n → K))) a c b (ordinaryCubicNominal n a c b)

/-- Ordinary cubic rank obtained by shrinking proxies and extending the known prefix. -/
theorem ordinary_cubic_prefix_of_computations [CharZero K] (hc : BDD.Computations.ComputeOK)
    {n a c b : ℕ} (hn : 10 ≤ n) (ha : (a+c)*(3*n-8) ≤ n.choose 3)
    (cut : b = 0 ∨ a*(3*n-8)+c*(n-2)+(b-1)*4+(3*n-8)*3 < n.choose 3) :
    OrdinaryCubicIndependent K n a c b := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply cubic_mixed_of_proxy (by omega : 6 ≤ n) _ cut
  rw [(BDD.Computations.cubic_and_pure_cone_of_computations (K := K) hc).1 n (a+c) (by omega)]
  simpa [Trivector.expectedRank,Trivector.D,Trivector.M,show n ≠ 7 by omega,show n ≠ 9 by omega] using ha

/-- Append ordinary cones to a realized cubic tangent prefix using the
stationarity cutoff for the cone family. -/
theorem ordinary_cubic_append_cones [Infinite K] {n a c R : ℕ} (hn : 6 ≤ n)
    (prefixRank : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Fin n → K))) a 0 0 R)
    (cut : c = 0 ∨ R+(c-1)*(n-2)+(3*n-8)*(n-2-1) < n.choose 3) :
    CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Fin n → K))) a c 0 (R+c*(n-2)) := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using prefixRank
  let H := Fin n → K
  let basis : Basis (Fin n) K H := Pi.basisFun K (Fin n)
  have hH : finrank K H = n := finrank_coord K _
  have hsize (i : CubicPiece) : i.size ≤ n := by cases i <;> simp [size] <;> omega
  let V (i : CubicPiece) := Submodule.span K (range (basis ∘ Fin.castLEEmb (hsize i)))
  have hV (i : CubicPiece) : finrank K (V i) = i.size :=
    (finrank_span_eq_card (basis.linearIndependent.comp _ (Fin.castLEEmb (hsize i)).injective)).trans
      (Fintype.card_fin _)
  let Q (i : CubicPiece) := i.space (V i)
  have hQ (i : CubicPiece) : finrank K (Q i) = i.nominal n := by
    simpa only [hH] using finrank_space i (V i) (hV i) (by rwa [hH])
  let d := count a 0 0
  obtain ⟨v,hv,hr⟩ := prefixRank
  rw [bot_sup_eq] at hr
  choose g hg using fun s : Slot d => ExteriorOrbit.exists_equiv_map_plane (V s.1)
    (Submodule.span K (range (v s))) ((hV s.1).trans
      ((finrank_span_eq_card (hv s)).trans (Fintype.card_fin _)).symm)
  have hgRank : R ≤ finrank K (ExteriorOrbit.orbitSum (Q ∘ Sigma.fst) g) := by
    change R ≤ finrank K ↥(⨆ s : Slot d, (Q s.1).map (exteriorPower.map 3 (g s).toLinearMap))
    rw [iSup_congr (fun s => (space_map_equiv s.1 (V s.1) (g s)).trans
      (congrArg (space s.1) (hg s)))]
    exact hr
  obtain ⟨u,hu⟩ := orbit_prefix_extension basis Q d .cone (P := 3*n-8)
    (by rw [hH]; omega) (by rw [hQ]; simp [nominal]; omega) (Nat.pos_of_ne_zero hc)
    (fun i _ => by rw [hQ]; cases i <;> simp [nominal] <;> omega)
    g hgRank (by rw [hQ,hH]; exact cut.resolve_left hc)
  have hcount : d + Pi.single CubicPiece.cone c = count a c 0 := by
    funext i
    cases i <;> simp [d,count]
  unfold CubicMixedRank
  rw [← hcount]
  choose w hw hspan using fun s : Slot (d + Pi.single CubicPiece.cone c) =>
    full_frame_of_plane (U := (V s.1).map (u s).toLinearMap)
      (((u s).finrank_map_eq (V s.1)).trans (hV s.1))
  refine ⟨w,hw,?_⟩
  rw [bot_sup_eq, iSup_congr (fun s => congrArg (space s.1) (hspan s))]
  change R+c*finrank K (Q CubicPiece.cone) ≤
    finrank K ↥(⨆ s, (Q s.1).map (exteriorPower.map 3 (u s).toLinearMap)) at hu
  rw [hQ, iSup_congr (fun s => space_map_equiv s.1 (V s.1) (u s))] at hu
  exact hu

theorem square_planes_with_radials {a c : ℕ} (hm : 5 ≤ finrank K H)
    (hcap : 3*a+c ≤ (finrank K H).choose 2) :
    ∃ (T : Fin a → Plane K H) (C : Fin c → Submodule K H),
      (∀ i, finrank K (C i) = 2) ∧
        3*a+c ≤ finrank K ↥((⨆ i, powerPiece (T i).val 2) ⊔ ⨆ i, powerPiece (C i) 2) := by
  obtain ⟨l,hl,hr⟩ := (square_interpolation (K := K) (V := H) (by omega) a).2
  rw [ite_eq_right (by omega),min_eq_left (by omega)] at hr
  obtain ⟨C,hC,hr'⟩ := radial_padding (by omega : 2 ≤ finrank K H) (spanPlanes l) c
  rw [exteriorPower.finrank_eq,hr,min_eq_right hcap] at hr'
  let e : Fin a ≃ Fin l.length := finCongr hl.symm
  refine ⟨fun j => l.get (e j),C,hC,?_⟩
  rw [e.surjective.iSup_comp (fun i => powerPiece (l.get i).val 2),← spanPlanes_eq_iSup]
  exact hr'.ge

private abbrev PeelSlots (a c b x : ℕ) := Fin a ⊕ (Fin c ⊕ (Fin b ⊕ Fin x))

private theorem peel_sup {α : Type*} [CompleteLattice α] {a c b x : ℕ}
    (f : PeelSlots a c b x → α) :
    (⨆ i, f i) = (⨆ i, f (.inl i)) ⊔ ((⨆ i, f (.inr (.inl i))) ⊔
      ((⨆ i, f (.inr (.inr (.inl i)))) ⊔ ⨆ i, f (.inr (.inr (.inr i))))) := by
  unfold PeelSlots at f
  rw [iSup_sum,iSup_sum,iSup_sum]

private def peelTag {a c b x : ℕ} : PeelSlots a c b x → PeelBlock
  | .inl _ => .tangent
  | .inr (.inl _) => .cone
  | .inr (.inr (.inl _)) => .insideCofactor
  | .inr (.inr (.inr _)) => .outsideCofactor

/-- One cofactor specialization with an actual shared tuple of full frames. -/
theorem ordinary_cubic_peel [Infinite K] {m a c b x : ℕ}
    (hm : 5 ≤ m) (hx : x ≤ b)
    (hL : ordinaryCubicNominal m a c (b-x)+x ≤ m.choose 3)
    (hR : 3*(a+x)+c ≤ m.choose 2)
    (child : OrdinaryCubicIndependent K m a c (b-x)) :
    OrdinaryCubicIndependent K (m+1) a c b := by
  let H := Fin m → K
  have hd : finrank K H = m := by simp [H]
  obtain ⟨T,C,B,hT,hC,hB,hr⟩ := (cubicMixedRank_iff_planes (H := H)).mp child
  let U := ((⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, wedgePiece (C i) 2)) ⊔
    ⨆ i, powerPiece (B i) 3
  obtain ⟨W,hW,hw⟩ := radial_padding (by omega : 3 ≤ finrank K H) U x
  rw [exteriorPower.finrank_eq,hd] at hw
  have hl : ordinaryCubicNominal m a c (b-x)+x ≤
      finrank K ↥(U ⊔ ⨆ i, powerPiece (W i) 3) := by
    rw [hw]
    exact le_min hL (Nat.add_le_add_right hr _)
  let I := PeelSlots a c (b-x) x
  let tag : I → PeelBlock := peelTag
  let L : I → Submodule K H := Sum.elim T (Sum.elim C (Sum.elim B W))
  have hdimL (i : I) : finrank K (L i) = (tag i).length 2 := by
    rcases i with i|i|i|i
    · exact hT i
    · exact hC i
    · exact hB i
    · exact hW i
  choose fL _ hfL using fun i => full_frame_of_plane (hdimL i)
  have hfL' : ordinaryCubicNominal m a c (b-x)+x ≤
      finrank K ↥(⨆ i, (tag i).left 2 (peelFrameSpan (K := K) 2 tag fL i)) := by
    have hspan (i : I) : peelFrameSpan (K := K) 2 tag fL i = L i := hfL i
    rw [iSup_congr (fun i => congrArg ((tag i).left 2) (hspan i)),peel_sup]
    change _ ≤ finrank K ↥((⨆ i, wedgePiece (T i) 2) ⊔
      ((⨆ i, wedgePiece (C i) 2) ⊔ ((⨆ i, powerPiece (B i) 3) ⊔ ⨆ i, powerPiece (W i) 3)))
    rw [← sup_assoc,← sup_assoc]
    exact hl
  obtain ⟨S,P,hP,hs⟩ := square_planes_with_radials (K := K) (H := H) (by omega : 5 ≤ finrank K H)
    (by rw [hd]; exact hR)
  let R : I → Submodule K H := Sum.elim (fun i => (S (i.castAdd x)).val)
    (Sum.elim P (Sum.elim B (fun i => (S (i.natAdd a)).val)))
  have hdimR (i : I) : finrank K (R i) = (tag i).length 2 := by
    rcases i with i|i|i|i
    · exact (S (i.castAdd x)).property
    · exact hP i
    · exact hB i
    · exact (S (i.natAdd a)).property
  choose fR _ hfR using fun i => full_frame_of_plane (hdimR i)
  have hfR' : 3*(a+x)+c ≤ finrank K ↥(⨆ i, (tag i).right 2 (peelFrameSpan (K := K) 2 tag fR i)) := by
    have hspan (i : I) : peelFrameSpan (K := K) 2 tag fR i = R i := hfR i
    rw [iSup_congr (fun i => congrArg ((tag i).right 2) (hspan i)),peel_sup]
    change _ ≤ finrank K ↥((⨆ i : Fin a, powerPiece (S (i.castAdd x)).val 2) ⊔
      ((⨆ i, powerPiece (P i) 2) ⊔ ((⨆ _ : Fin (b-x), ⊥) ⊔
        ⨆ i : Fin x, powerPiece (S (i.natAdd a)).val 2)))
    rw [iSup_bot,bot_sup_eq]
    rw [PureCone.iSup_partition (fun i : Fin (a+x) => powerPiece (S i).val 2)] at hs
    rw [sup_comm (⨆ i, powerPiece (P i) 2),← sup_assoc]
    exact hs
  obtain ⟨f,hf,h⟩ := cofactor_peeling_of_child_ranks (Pi.basisFun K (Fin m)) 2 (by decide)
    tag (fun i => by
      rw [Fintype.card_fin]
      rcases i with i|i|i|i
      · change 3 ≤ m; omega
      · change 2 ≤ m; omega
      · change 4 ≤ m; omega
      · change 3 ≤ m; omega)
    ⟨fL,hfL'⟩ ⟨fR,hfR'⟩
  let V (i : I) := peelFrameSpan (K := K) 2 tag f i
  have hV (i : I) : finrank K (V i) = (tag i).length 2 :=
    (finrank_span_eq_card (hf i)).trans (Fintype.card_fin _)
  let T' (i : Fin a) := (V (.inl i)).map (LinearMap.inl K H K)
  let C' (i : Fin c) := (V (.inr (.inl i))).map (LinearMap.inl K H K)
  let B₀ (i : Fin (b-x)) := (V (.inr (.inr (.inl i)))).map (LinearMap.inl K H K)
  let B₁ (i : Fin x) := outside (V (.inr (.inr (.inr i)))) 0
  let e : Fin (b-x) ⊕ Fin x ≃ Fin b :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hx))
  let B' (i : Fin b) := Sum.elim B₀ B₁ (e.symm i)
  have hbig : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (H × K))) a c b
      (ordinaryCubicNominal (m+1) a c b) := by
    apply cubicMixedRank_iff_planes.mpr
    refine ⟨T',C',B',?_,?_,?_,?_⟩
    · intro i
      exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans (hV (.inl i))
    · intro i
      exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans (hV (.inr (.inl i)))
    · have hb' (j : Fin (b-x) ⊕ Fin x) :
          finrank K ↥(Sum.elim B₀ B₁ j) = 4 := by
        rcases j with j|j
        · exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm.trans
            (hV (.inr (.inr (.inl j))))
        · change finrank K (B₁ j) = 4
          change finrank K (outside (V (.inr (.inr (.inr j)))) 0) = 4
          rw [finrank_outside,hV]
          rfl
      exact fun i => hb' (e.symm i)
    · rw [← e.surjective.iSup_comp (fun i => powerPiece (B' i) 3)]
      have hcomp : (fun j => powerPiece (B' (e j)) 3) =
          (fun j => powerPiece (Sum.elim B₀ B₁ j) 3) := by
        funext j
        change powerPiece (Sum.elim B₀ B₁ (e.symm (e j))) 3 = _
        rw [e.symm_apply_apply]
      rw [hcomp,iSup_sum]
      simp only [Sum.elim_inl,Sum.elim_inr]
      have hb : ordinaryCubicNominal (m+1) a c b =
          ordinaryCubicNominal m a c (b-x)+x+(3*(a+x)+c) := by
        unfold ordinaryCubicNominal
        rw [show 3*(m+1)-8 = (3*m-8)+3 by omega,show m+1-2 = m-2+1 by omega]
        nth_rw 1 [show b = b-x+x by omega]
        ring
      rw [hb]
      rw [peel_sup] at h
      change _ ≤ finrank K ↥((⨆ i, wedgePiece (T' i) 2) ⊔
        ((⨆ i, wedgePiece (C' i) 2) ⊔ ((⨆ i, powerPiece (B₀ i) 3) ⊔
          ⨆ i, powerPiece (B₁ i) 3))) at h
      change _ ≤ finrank K ↥(((⨆ i, wedgePiece (T' i) 2) ⊔ (⨆ i, wedgePiece (C' i) 2)) ⊔
        ((⨆ i, powerPiece (B₀ i) 3) ⊔ (⨆ i, powerPiece (B₁ i) 3)))
      rw [sup_assoc]
      exact h
  let E : (H × K) ≃ₗ[K] (Fin (m+1) → K) := LinearEquiv.ofFinrankEq _ _ (by simp [H])
  simpa only [Submodule.map_bot] using hbig.map_equiv E

end
end BDD.GeneralDegree.CubicAlternative
