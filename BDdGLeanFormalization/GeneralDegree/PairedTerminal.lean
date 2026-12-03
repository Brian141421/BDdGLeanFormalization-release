module

public import BDdGLeanFormalization.GeneralDegree.PairedMixedFrames
public import BDdGLeanFormalization.GeneralDegree.RightFamilies

/-! # Soundness of the paired mixed terminal -/

open Module Set exteriorPower PolynomialRank.Families
open PureCone

namespace BDD.GeneralDegree

@[expose] public section

def Terminal.pairedRight (s : MixedState) (beta m c : ℕ) : RightSystem :=
  ⟨replayCapacity (s.degree-1) s.height,
    [(s.tangents,tangentSize (s.degree-1) s.height),(m,2*s.height+1),(c,s.height+1)],beta,0⟩

theorem Terminal.check_paired {s : MixedState} {beta m c : ℕ}
    (checked : Terminal.check s (.paired beta m c) = true) :
    s.blocks = [] ∧ 4 ≤ s.degree ∧ 2 ≤ s.height ∧
    beta+2*m+c = s.cones ∧ (s.tangents+beta)*s.height+m = capacity s.degree (s.height-1) ∧
    (Terminal.pairedRight s beta m c).rect = true := by
  unfold Terminal.check at checked
  cases hp : s.projections with
  | none => simp [hp,pure,Id.run] at checked
  | some ps =>
    simp only [hp,pure,Id.run] at checked
    split at checked
    · simp at checked
    · rename_i hg
      have hv : s.validBudget ps = true ∧ s.offset = 0 := by simpa using hg
      have hh : 2 ≤ s.height := by
        have v := hv.1
        simp only [MixedState.validBudget,Bool.and_eq_true,decide_eq_true_eq] at v
        exact v.2.2.1
      simp only [Bool.and_eq_true,decide_eq_true_eq,replayCapacity_eq] at checked
      exact ⟨List.isEmpty_iff.mp checked.1.1,checked.1.2.1,hh,
        checked.1.2.2.1,checked.1.2.2.2,
        by simpa only [Terminal.pairedRight,replayCapacity_eq] using checked.2⟩

namespace PairedMixed

variable {K H ι : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  {a t b c m : ℕ}

theorem left_witness (U : Fin (t+b) → Submodule K H) (hU : ∀ i, finrank K (U i) = a+2)
    {l : ℕ} (hr : finrank K ↥(⨆ i, wedgePiece (U i) (a+2))+m = l)
    (hcap : l ≤ finrank K (⋀[K]^(a+3) H)) :
    ∃ f : Frames H a t b c m, l ≤ finrank K (left (K := K) f) := by
  obtain ⟨g,hg⟩ := HyperplaneStep.left_witness (c := c) U hU hr hcap
  let f : Frames H a t b c m
    | .inl i => g (.inl (i.castAdd b))
    | .inr (.inl i) => g (.inl (i.natAdd t))
    | .inr (.inr (.inl i)) => g (.inr (.inl i))
    | .inr (.inr (.inr i)) => g (.inr (.inr i))
  have he : HyperplaneStep.left (K := K) g = left (K := K) f := by
    unfold HyperplaneStep.left left
    simp only [iSup_sum]
    rw [PureCone.iSup_partition (fun i => HyperplaneStep.leftBlock (K := K) g (.inl i))]
    let A := ⨆ i : Fin t, HyperplaneStep.leftBlock (K := K) g (.inl (i.castAdd b))
    let B := ⨆ i : Fin b, HyperplaneStep.leftBlock (K := K) g (.inl (i.natAdd t))
    let C := (⨆ i : Fin c, HyperplaneStep.leftBlock (K := K) g (.inr (.inl i))) ⊔
      ⨆ i : Fin m, HyperplaneStep.leftBlock (K := K) g (.inr (.inr i))
    rw [HyperplaneStep.left]
    simp only [iSup_sum]
    exact sup_assoc A B C
  exact ⟨f,(congrArg (fun S : Submodule K (⋀[K]^(a+3) H) => l ≤ finrank K S) he) ▸ hg⟩

variable [Infinite K] [Fintype ι] [LinearOrder ι] [Nonempty ι]

theorem right_witness (B : Basis ι K H) {s : MixedState} {beta m c : ℕ}
    (hq : s.degree = a+3) (hh : 2 ≤ s.height)
    (hd : finrank K H = s.degree+s.height-1)
    (checked : (Terminal.pairedRight s beta m c).rect = true) :
    ∃ f : Frames H a s.tangents beta c m,
      capacity (s.degree-1) s.height ≤ finrank K (right (K := K) f) := by
  let p : List (RightKind × ℕ) := [(.tangent,s.tangents),(.paired,m),(.cone,c)]
  have hav : a+1+2 ≤ finrank K H := by omega
  have ht : RightKind.tangent.dimension (a+1) (finrank K H) = tangentSize (s.degree-1) s.height := by
    simp only [RightKind.dimension,tangentSize]
    rw [show finrank K H-(a+1+1) = s.height by omega,show s.degree-1 = a+1+1 by omega]
  have hp : RightKind.paired.dimension (a+1) (finrank K H) = 2*s.height+1 := by
    simp only [RightKind.dimension, Nat.add_one_ne_zero, ite_false]
    rw [show finrank K H-(a+1) = s.height+1 by omega]
    omega
  have hc : RightKind.cone.dimension (a+1) (finrank K H) = s.height+1 := by
    change finrank K H-(a+1) = s.height+1
    omega
  have hn : (finrank K H).choose (a+1+1) = replayCapacity (s.degree-1) s.height := by
    rw [replayCapacity_eq,capacity,show s.degree-1=a+1+1 by omega,hd,hq]
    congr 1
    omega
  have he : RightSystem.mk ((finrank K H).choose (a+1+1))
      (p.map fun (p,c) => (c,p.dimension (a+1) (finrank K H))) beta 0 =
        Terminal.pairedRight s beta m c := by
    simp only [Terminal.pairedRight,p,List.map_cons,List.map_nil,hn,ht,hp,hc]
  obtain ⟨v,U,_,hU,hr⟩ := RightKind.exists_right_frames_of_rect B (a+1) hav p beta 0 (he ▸ checked)
  have hm : capacity (s.degree-1) s.height ≤
      finrank K ↥((⨆ i : Slot (rightMultiplicity p), i.1.piece (a+1) (v i)) ⊔
        ⨆ i, powerPiece (U i) (a+2)) := by
    have hbud := RightSystem.rect_budget checked
    change ((Terminal.pairedRight s beta m c).nominal : ℤ) =
      (replayCapacity (s.degree-1) s.height : ℤ) + 0 at hbud
    have hn' : (Terminal.pairedRight s beta m c).nominal = replayCapacity (s.degree-1) s.height := by
      omega
    have tgt : min (Terminal.pairedRight s beta m c).ambient (Terminal.pairedRight s beta m c).nominal =
        capacity (s.degree-1) s.height := by
      rw [hn']
      exact (min_self _).trans (replayCapacity_eq _ _)
    rw [← tgt, ← he]
    exact hr
  have hmul (x : RightKind) : rightMultiplicity p x =
      match x with | .tangent => s.tangents | .paired => m | .cone => c | .cofactor => 0 := by
    cases x <;> simp [p,rightMultiplicity,Pi.add_apply]
  let iT (i : Fin s.tangents) : Slot (rightMultiplicity p) :=
    ⟨.tangent,Fin.cast (hmul .tangent).symm i⟩
  let iP (i : Fin m) : Slot (rightMultiplicity p) := ⟨.paired,Fin.cast (hmul .paired).symm i⟩
  let iC (i : Fin c) : Slot (rightMultiplicity p) := ⟨.cone,Fin.cast (hmul .cone).symm i⟩
  choose u hu using fun i => HyperplaneStep.frame_of_plane (hU i)
  let f : Frames H a s.tangents beta c m
    | .inl i => v (iT i) ∘ RightKind.tangent.rows (a+1) false
    | .inr (.inl i) => u i
    | .inr (.inr (.inl i)) => v (iC i) ∘ RightKind.cone.rows (a+1) false
    | .inr (.inr (.inr i)) => v (iP i)
  let g : HyperplaneStep.FrameTuple H a beta c m := fun i => f (.inr i)
  let P (i : HyperplaneStep.Index beta c m) := HyperplaneStep.rightBlock (K := K) g i
  refine ⟨f,hm.trans (Submodule.finrank_mono ?_)⟩
  apply sup_le
  · apply iSup_le
    rintro ⟨tag,j⟩
    cases tag with
    | tangent =>
      have he : iT (Fin.cast (hmul .tangent) j) = ⟨.tangent,j⟩ := by simp [iT]
      have hh := le_iSup (fun i => wedgePiece (tangentSlope (K := K) f i) (a+1))
        (Fin.cast (hmul .tangent) j)
      change RightKind.tangent.piece (a+1) (v (iT (Fin.cast (hmul .tangent) j))) ≤ _ at hh
      rw [he] at hh
      exact hh.trans le_sup_left
    | cofactor => exact (Fin.cast (hmul .cofactor) j).elim0
    | cone =>
      have he : iC (Fin.cast (hmul .cone) j) = ⟨.cone,j⟩ := by simp [iC]
      have hh := le_iSup P (.inr (.inl (Fin.cast (hmul .cone) j)))
      change RightKind.cone.piece (a+1) (v (iC (Fin.cast (hmul .cone) j))) ≤ _ at hh
      rw [he] at hh
      exact hh.trans le_sup_right
    | paired =>
      have he : iP (Fin.cast (hmul .paired) j) = ⟨.paired,j⟩ := by simp [iP]
      have hh := le_iSup P (.inr (.inr (Fin.cast (hmul .paired) j)))
      change RightKind.paired.piece (a+1) (v (iP (Fin.cast (hmul .paired) j))) ≤ _ at hh
      rw [he] at hh
      exact hh.trans le_sup_right
  · apply iSup_le
    intro i
    have hh := le_iSup P (.inl i)
    change powerPiece (Submodule.span K (range (u i))) (a+2) ≤ _ at hh
    rw [hu] at hh
    exact hh.trans le_sup_right

end PairedMixed

set_option maxHeartbeats 800000 in
/-- The paired construction needs one right witness on the actual shared
frames. The same proof then applies independently of its rank criterion. -/
theorem Terminal.paired_fills_of_actual_right {K : Type*} [Field K] [Infinite K]
    {s : MixedState} {beta m c : ℕ}
    (hq : 4 ≤ s.degree) (hh : 2 ≤ s.height)
    (hcount : beta+2*m+c = s.cones)
    (hleft : (s.tangents+beta)*s.height+m = capacity s.degree (s.height-1))
    (ih : Interpolates K s.degree (s.height-1))
    (hright : ∃ f : PairedMixed.Frames (ExteriorSquare.Coord K (s.degree+s.height-1))
        (s.degree-3) s.tangents beta c m,
      capacity (s.degree-1) s.height ≤ finrank K (PairedMixed.right (K := K) f)) :
    OrdinaryMixedFills K (ExteriorSquare.Coord K (s.degree+s.height)) s.degree s.tangents s.cones := by
  let a := s.degree-3
  have ha : s.degree = a+3 := by dsimp [a]; omega
  let h := s.height
  let q := s.degree
  let n := q+h-1
  let H := ExteriorSquare.Coord K n
  let B := Pi.basisFun K (Fin n)
  let : Nonempty (Fin n) := ⟨⟨0,by dsimp [n,q,h]; omega⟩⟩
  let L := capacity q (h-1)
  let R := capacity (q-1) h
  have hn : q+(h-1) = n := by dsimp [n,h]; omega
  have hnL : finrank K (⋀[K]^(a+3) H) = L := by
    rw [exteriorPower.finrank_eq,ExteriorSquare.finrank_coord, ← hn, ← ha]
    rfl
  have hgoal : ∃ U : Fin (s.tangents+beta) → Submodule K H,
      (∀ i, finrank K (U i) = a+2) ∧
      finrank K ↥(⨆ i, wedgePiece (U i) (a+2))+m = L := by
    unfold Interpolates at ih
    change InterpolatesIn K (ExteriorSquare.Coord K (q+(h-1))) q at ih
    rw [hn,show q = a+3 from ha] at ih
    obtain ⟨U,hU,hr⟩ := ih (s.tangents+beta)
    have he : (⨆ i, PureCone.cone (a+3) (U i)) = ⨆ i, wedgePiece (U i) (a+2) :=
      iSup_congr (fun i => degreeFiltration_succ (U i) (a+2))
    have hr' := (congrArg (fun A : Submodule K (⋀[K]^(a+3) H) => finrank K A) he).symm.trans hr
    rw [ExteriorSquare.finrank_coord,show n-(a+3-1)=h by dsimp [n,q,h]; omega] at hr'
    have hcrit : n.choose (a+3) = L := by rw [← hn,← ha]; rfl
    have hl : (s.tangents+beta)*h+m = L := hleft
    have hle : (s.tangents+beta)*h ≤ L := Nat.le.intro hl
    rw [hcrit,min_eq_left hle] at hr'
    exact ⟨U,hU,hr'.symm ▸ hl⟩
  obtain ⟨U,hU,hUr⟩ := hgoal
  have hAvail : a+3 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    dsimp [n,q,h]
    omega
  obtain ⟨f,hf,hL,hR⟩ := PairedMixed.shared_frames B hAvail
    (PairedMixed.left_witness (c := c) U hU hUr hnL.ge)
    hright
  have hP := PairedMixed.parent_rank f hf hL hR
  have hcount' : beta+c+2*m = s.cones := by omega
  have hsum : L+R = capacity q h := by
    unfold L R capacity
    rw [hn,show q-1+h=n by dsimp [n]; omega]
    exact HyperplaneBudgets.capacity_sum _ _ (by omega)
  rw [hcount',hsum] at hP
  have hp := hP.map (hyperplaneCoordEquiv K q h (by omega))
  obtain ⟨T,C,hT,hC,hr⟩ := ordinaryMixedRank_succ_iff.mp hp
  have htop : ((⨆ i, wedgePiece (T i) (a+2)) ⊔ ⨆ j, wedgePiece (C j) (a+2)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    have hd : finrank K (⋀[K]^(a+3) (ExteriorSquare.Coord K (q+h))) = capacity q h := by
      rw [exteriorPower.finrank_eq,ExteriorSquare.finrank_coord]
      exact congrArg ((q+h).choose) ha.symm
    exact hd.le.trans hr
  suffices OrdinaryMixedFills K (ExteriorSquare.Coord K (q+h)) (a+3) s.tangents s.cones by
    exact (congrArg (fun d => OrdinaryMixedFills K (ExteriorSquare.Coord K (q+h)) d
      s.tangents s.cones) ha.symm) ▸ this
  refine ⟨T,C,hT,hC,?_⟩
  exact ((congrArg₂ (· ⊔ ·)
    (iSup_congr fun i => degreeFiltration_succ (T i) (a+2))
    (iSup_congr fun i => degreeFiltration_succ (C i) (a+2)))).trans htop


/-- A checked paired terminal fills from pure-cone interpolation at one smaller height. -/
theorem Terminal.paired_fills_of_interpolates {K : Type*} [Field K] [Infinite K]
    {s : MixedState} {beta m c : ℕ}
    (checked : Terminal.check s (.paired beta m c) = true)
    (ih : Interpolates K s.degree (s.height-1)) :
    OrdinaryMixedFills K (ExteriorSquare.Coord K (s.degree+s.height)) s.degree s.tangents s.cones := by
  obtain ⟨_,hq,hh,hcount,hleft,hrect⟩ := Terminal.check_paired checked
  have hn : 0 < s.degree+s.height-1 := by omega
  let : Nonempty (Fin (s.degree+s.height-1)) := ⟨⟨0,hn⟩⟩
  apply Terminal.paired_fills_of_actual_right hq hh hcount hleft ih
  exact PairedMixed.right_witness (Pi.basisFun K _) (by omega) hh
    (ExteriorSquare.finrank_coord _ _) hrect

end
end BDD.GeneralDegree
