module

public import BDdGLeanFormalization.GeneralDegree.CommonFrames
public import BDdGLeanFormalization.PureConeFrameLift

/-! # Shared polynomial frames for paired-cone transfers -/

open Module Set exteriorPower exteriorPower.Hyperplane PolynomialRank MvPolynomial
open scoped Classical

namespace BDD.GeneralDegree

@[expose] public section

variable {K H ι I : Type*} [Field K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

/-- The projected paired cones share the rows indexed by the intersection
of the two supports. The spare row is reserved for the motion. -/
noncomputable def pairedFrameRight {k : ℕ} (s t : Finset (Fin (k+2))) (f : Fin (k+2) → H)
    : Submodule K (⋀[K]^(k+1) H) :=
  wedgePiece (Submodule.span K (f '' (s : Set (Fin (k+2))))) k ⊔
    wedgePiece (Submodule.span K (f '' (t : Set (Fin (k+2))))) k

/-- Sum of the two actual moving ambient cone pieces. -/
noncomputable def pairedFrameParent {k : ℕ} (s t : Finset (Fin (k+2))) (u : Fin (k+2))
    (f : Fin (k+2) → H) : Submodule K (⋀[K]^(k+2) (H × K)) :=
  wedgePiece (outside (Submodule.span K (f '' (s : Set (Fin (k+2))))) 0) (k+1) ⊔
    wedgePiece (outside (Submodule.span K (f '' (t : Set (Fin (k+2))))) (f u)) (k+1)

/-- Separate radial and flag witnesses for a collection of paired-cone
blocks give one full-frame configuration of the actual moving cones. -/
theorem paired_frames_of_child_ranks [Infinite K] [Fintype ι] [LinearOrder ι] [Fintype I]
    (b : Basis ι K H) {k : ℕ} (available : k+2 ≤ Fintype.card ι)
    (s t : Finset (Fin (k+2))) (hs : s.card = k) (ht : t.card = k)
    (hst : (s ∪ t).card = k+1) (u : Fin (k+2)) (hu : u ∉ s ∪ t)
    {l r : ℕ}
    (hL : ∃ f : I → Fin (k+2) → H,
      l ≤ finrank K ↥(⨆ i, powerPiece (Submodule.span K (Set.range (f i))) (k+2)))
    (hR : ∃ f : I → Fin (k+2) → H,
      r ≤ finrank K ↥(⨆ i, pairedFrameRight (K := K) s t (f i))) :
    ∃ f : I → Fin (k+2) → H, (∀ i, LinearIndependent K (f i)) ∧
      l+r ≤ finrank K ↥(⨆ i, pairedFrameParent (K := K) s t u (f i)) := by
  let L := (b.exteriorPower (k+2)).equivFun
  let R := (b.exteriorPower (k+1)).equivFun
  let d : I → ℕ := fun _ => k+2
  let F (x : (Σ i, Fin (d i) × ι) → K) (i : I) := frameAt b (fun a => x ⟨i,a⟩)
  let A := commonFrameMatrix (d := d) (p := fun _ => k+2) (c := fun _ => Unit)
    b (fun _ _ => L.toLinearMap)
  let src : I × Bool → I := Prod.fst
  let select : Bool → Fin k → Fin (k+2) := fun z =>
    if z then t.orderEmbOfFin ht else s.orderEmbOfFin hs
  let B := subframeMatrix (d := d) (p := fun _ => k) (c := fun _ => ι) b
    (fun _ j => R.toLinearMap.comp (wedgeRight k (b j))) src (fun i => select i.2)
  have hA (x : (Σ i, Fin (d i) × ι) → K) :
      colSpace A x = (⨆ i, powerPiece (Submodule.span K (Set.range (F x i))) (k+2)).map L.toLinearMap := by
    dsimp only [A]
    rw [colSpace_commonFrameMatrix, Submodule.map_iSup]
    simp [F]
  have hsel (x : (Σ i, Fin (d i) × ι) → K) (i : I) (z : Bool) :
      Set.range (F x i ∘ select z) = F x i '' (if z then (t : Set (Fin (k+2))) else s) := by
    rw [Set.range_comp]
    cases z
    · simp [select, Finset.range_orderEmbOfFin]
    · simp [select, Finset.range_orderEmbOfFin]
  have hB (x : (Σ i, Fin (d i) × ι) → K) :
      colSpace B x = (⨆ i, pairedFrameRight (K := K) s t (F x i)).map R.toLinearMap := by
    dsimp only [B]
    rw [colSpace_subframeMatrix, iSup_prod, Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    have hpart (z : Bool) :
        (⨆ j : ι, (powerPiece (Submodule.span K (Set.range (F x i ∘ select z))) k).map
          (R.toLinearMap.comp (wedgeRight k (b j)))) =
        (wedgePiece (Submodule.span K (Set.range (F x i ∘ select z))) k).map R.toLinearMap := by
      rw [wedgePiece_eq_iSup_wedgeRight b, Submodule.map_iSup]
      exact iSup_congr fun j => Submodule.map_comp _ _ _
    change (⨆ z : Bool, ⨆ j : ι,
      (powerPiece (Submodule.span K (Set.range (F x i ∘ select z))) k).map
        (R.toLinearMap.comp (wedgeRight k (b j)))) = _
    simp_rw [hpart, hsel]
    simp [iSup_bool_eq, pairedFrameRight, Submodule.map_sup, sup_comm]
  have he (f : I → Fin (k+2) → H) : ∃ x, F x = f :=
    commonFrameAt_surjective b f
  have lrank : ∃ x, l ≤ (A.map (eval x)).rank := by
    obtain ⟨f,hf⟩ := hL
    obtain ⟨x,hx⟩ := he f
    refine ⟨x, ?_⟩
    rw [Matrix.rank_eq_finrank_span_cols, show Submodule.span K _ = colSpace A x from rfl,
      hA, L.finrank_map_eq, hx]
    exact hf
  have rrank : ∃ x, r ≤ (B.map (eval x)).rank := by
    obtain ⟨f,hf⟩ := hR
    obtain ⟨x,hx⟩ := he f
    refine ⟨x, ?_⟩
    rw [Matrix.rank_eq_finrank_span_cols, show Submodule.span K _ = colSpace B x from rfl,
      hB, R.finrank_map_eq, hx]
    exact hf
  obtain ⟨x,hx,hl,hr⟩ := PureCone.simultaneous_child_ranks A B
    (generic_commonFullFrames b (d := d) fun _ => available) lrank rrank
  rw [Matrix.rank_eq_finrank_span_cols, show Submodule.span K _ = colSpace A x from rfl,
    hA, L.finrank_map_eq] at hl
  rw [Matrix.rank_eq_finrank_span_cols, show Submodule.span K _ = colSpace B x from rfl,
    hB, R.finrank_map_eq] at hr
  let P (i : I) := PureCone.pairSpan
    (wedgePiece (Submodule.span K (F x i '' (s : Set (Fin (k+2))))) k)
    (wedgePiece (Submodule.span K (F x i '' (t : Set (Fin (k+2))))) k)
    (wedgeRight (k+1) (F x i u))
  have hfull : (↑(insert u (s ∪ t)) : Set (Fin (k+2))) = Set.univ := by
    have h := Finset.card_insert_of_notMem hu
    rw [hst] at h
    have heq : insert u (s ∪ t) = Finset.univ :=
      Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin _).symm)
    simp [heq]
  have hP (i : I) : pairedFrameParent (K := K) s t u (F x i) = (P i).map (join (k+1)) :=
    (PureCone.paired_cone_of_frame (F x i) (hx i) s t hs ht hst hu).1
  have hleft (i : I) :
      PureCone.leftTrace (P i) = powerPiece (Submodule.span K (Set.range (F x i))) (k+2) := by
    simpa only [hfull, Set.image_univ] using
      PureCone.paired_cone_radial_of_frame (F x i) (hx i) s t hs ht hst hu
  have hright (i : I) : PureCone.rightTrace (P i) = pairedFrameRight (K := K) s t (F x i) :=
    PureCone.rightTrace_pair _ _ _
  have hLt : (⨆ i, powerPiece (Submodule.span K (Set.range (F x i))) (k+2)) ≤
      PureCone.leftTrace (⨆ i, P i) :=
    iSup_le fun i => hleft i ▸ Submodule.comap_mono (le_iSup P i)
  have hRt : (⨆ i, pairedFrameRight (K := K) s t (F x i)) = PureCone.rightTrace (⨆ i, P i) := by
    rw [PureCone.rightTrace, Submodule.map_iSup]
    exact iSup_congr (fun i => (hright i).symm)
  refine ⟨F x, hx, ?_⟩
  rw [show (⨆ i, pairedFrameParent (K := K) s t u (F x i)) =
    (⨆ i, (P i).map (join (k+1))) from iSup_congr hP, ← Submodule.map_iSup]
  rw [← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq, PureCone.finrank_trace]
  exact Nat.add_le_add (hl.trans (Submodule.finrank_mono hLt)) (hRt ▸ hr)

/-- The first core rows are shared, with an additional row for each plane. -/
def standardPairRows (a : ℕ) (second : Bool) : Fin (a+1) ↪ Fin (a+3) where
  toFun j := ⟨if j.val < a then j.val else a+(if second then 1 else 0), by
    split <;> (cases second <;> first | omega | simp_all)⟩
  inj' := by
    intro x y he
    apply Fin.ext
    have h := congrArg Fin.val he
    change (if x.val < a then x.val else a+(if second then 1 else 0)) =
      (if y.val < a then y.val else a+(if second then 1 else 0)) at h
    split_ifs at h <;> omega

def standardPairSupport (a : ℕ) (second : Bool) : Finset (Fin (a+3)) :=
  Finset.univ.map (standardPairRows a second)

theorem standardPairSupport_card (a : ℕ) (second : Bool) :
    (standardPairSupport a second).card = a+1 := by
  simp [standardPairSupport]

theorem range_standardPairRows (a : ℕ) (second : Bool) :
    Set.range (standardPairRows a second) = (standardPairSupport a second : Set (Fin (a+3))) := by
  simp [standardPairSupport, Finset.coe_map, Set.image_univ]

omit [AddCommGroup H] in
theorem standardPairRows_snoc {a : ℕ} (v : Fin a → H) (x y u : H) (second : Bool) :
    (Fin.snoc (Fin.snoc (Fin.snoc v x) y) u : Fin (a+3) → H) ∘ standardPairRows a second =
      Fin.snoc v (if second then y else x) := by
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · cases second
    · have h : standardPairRows a false (Fin.last a) = (Fin.last a).castSucc.castSucc := by
        apply Fin.ext
        simp [standardPairRows]
      simp only [Function.comp_apply, h, Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true,
        ite_false]
    · have h : standardPairRows a true (Fin.last a) = (Fin.last (a+1)).castSucc := by
        apply Fin.ext
        simp [standardPairRows]
      simp only [Function.comp_apply, h, Fin.snoc_castSucc, Fin.snoc_last, ite_true]
  · have h : standardPairRows a second t.castSucc = t.castSucc.castSucc.castSucc := by
      apply Fin.ext
      simp [standardPairRows, t.isLt]
    simp only [Function.comp_apply, h, Fin.snoc_castSucc]

/-- A right flag of the required dimensions lifts to a full parameter frame
for the concrete pair. The final motion row is supplied by extending a basis
of the flag, independently of the right cone spaces. -/
theorem exists_pairedFrame_of_right_flag {a : ℕ} {S T : Submodule K H}
    (hS : finrank K S = a+1) (hT : finrank K T = a+1)
    (hI : finrank K ↥(S ⊓ T) = a) (hH : a+2 < finrank K H) :
    ∃ f : Fin (a+3) → H, LinearIndependent K f ∧
      Submodule.span K (f '' (standardPairSupport a false : Set (Fin (a+3)))) = S ∧
      Submodule.span K (f '' (standardPairSupport a true : Set (Fin (a+3)))) = T := by
  obtain ⟨v,x,y,u,hi,hs,ht⟩ := PureCone.paired_right_frame_lift hS hT hI hH
  let f : Fin (a+3) → H := Fin.snoc (Fin.snoc (Fin.snoc v x) y) u
  refine ⟨f,hi,?_,?_⟩
  · rw [← range_standardPairRows, ← Set.range_comp]
    change Submodule.span K (Set.range ((Fin.snoc (Fin.snoc (Fin.snoc v x) y) u :
      Fin (a+3) → H) ∘ standardPairRows a false)) = S
    rw [standardPairRows_snoc]
    exact hs
  · rw [← range_standardPairRows, ← Set.range_comp]
    change Submodule.span K (Set.range ((Fin.snoc (Fin.snoc (Fin.snoc v x) y) u :
      Fin (a+3) → H) ∘ standardPairRows a true)) = T
    rw [standardPairRows_snoc]
    exact ht

private theorem mem_standardPairSupport {a : ℕ} {second : Bool} {i : Fin (a+3)} :
    i ∈ standardPairSupport a second ↔ i.val < a ∨ i.val = a+(if second then 1 else 0) := by
  rw [standardPairSupport, Finset.mem_map]
  constructor
  · rintro ⟨j,_,h⟩
    have he := congrArg Fin.val h
    change (if j.val < a then j.val else a+(if second then 1 else 0)) = i.val at he
    split at he <;> omega
  · rintro (h | h)
    · exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext (ite_eq_left h)⟩
    · refine ⟨Fin.last a, Finset.mem_univ _, Fin.ext ?_⟩
      change (if a < a then a else a+(if second then 1 else 0)) = i.val
      rwa [ite_eq_right (Nat.lt_irrefl _), eq_comm]

theorem standardPairSupport_union (a : ℕ) :
    standardPairSupport a false ∪ standardPairSupport a true =
      Finset.univ.erase (Fin.last (a+2)) := by
  ext i
  simp only [Finset.mem_union, mem_standardPairSupport, Bool.false_eq_true, ite_false,
    ite_true, Nat.add_zero, Finset.mem_erase, Finset.mem_univ, and_true]
  have hi : i = Fin.last (a+2) ↔ i.val = a+2 := Fin.ext_iff
  rw [ne_eq, hi]
  omega

/-- A tuple of independently chosen right flags is a valid right witness for
the common paired frame model. The left rank can be supplied independently. -/
theorem paired_frames_of_flag_ranks [Infinite K] [Fintype ι] [LinearOrder ι] [Fintype I]
    (b : Basis ι K H) {a : ℕ} (available : a+3 ≤ Fintype.card ι) {l r : ℕ}
    (hL : ∃ f : I → Fin (a+3) → H,
      l ≤ finrank K ↥(⨆ i, powerPiece (Submodule.span K (Set.range (f i))) (a+3)))
    (hR : ∃ S T : I → Submodule K H,
      (∀ i, finrank K (S i) = a+1 ∧ finrank K (T i) = a+1 ∧
        finrank K ↥(S i ⊓ T i) = a) ∧
      r ≤ finrank K ↥(⨆ i, wedgePiece (S i) (a+1) ⊔ wedgePiece (T i) (a+1))) :
    ∃ f : I → Fin (a+3) → H, (∀ i, LinearIndependent K (f i)) ∧
      l+r ≤ finrank K ↥(⨆ i, pairedFrameParent (K := K)
        (standardPairSupport a false) (standardPairSupport a true) (Fin.last (a+2)) (f i)) := by
  have hc : (standardPairSupport a false ∪ standardPairSupport a true).card = a+2 := by
    simp [standardPairSupport_union]
  have hu : Fin.last (a+2) ∉ standardPairSupport a false ∪ standardPairSupport a true := by
    simp [standardPairSupport_union]
  apply paired_frames_of_child_ranks b available _ _ (standardPairSupport_card a false)
    (standardPairSupport_card a true) hc _ hu hL
  obtain ⟨S,T,hd,hr⟩ := hR
  have hh : a+2 < finrank K H := by rw [Module.finrank_eq_card_basis b]; omega
  choose f _ hS hT using fun i => exists_pairedFrame_of_right_flag (hd i).1
    (hd i).2.1 (hd i).2.2 hh
  refine ⟨f, ?_⟩
  have he := iSup_congr (fun i => show pairedFrameRight (K := K)
      (standardPairSupport a false) (standardPairSupport a true) (f i) =
      wedgePiece (S i) (a+1) ⊔ wedgePiece (T i) (a+1) by
    unfold pairedFrameRight
    rw [hS i,hT i])
  rwa [he]

end

end BDD.GeneralDegree
