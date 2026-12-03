module

public import BDdGLeanFormalization.PureConeFamilies
public import BDdGLeanFormalization.GeneralDegree.OrdinarySplit

/-! # Shared frames for the pure-cone hyperplane specialization -/

open Module Set Set.powersetCard exteriorPower exteriorPower.Hyperplane PolynomialRank MvPolynomial
open BDD.GeneralDegree
open scoped Classical

namespace PureCone.HyperplaneStep

@[expose] public section

abbrev Index (b c m : ℕ) := Fin b ⊕ Fin c ⊕ Fin m

abbrev size {b c m : ℕ} (a : ℕ) : Index b c m → ℕ
  | .inl _ => a+2
  | .inr (.inl _) => a+1
  | .inr (.inr _) => a+3

abbrev FrameTuple (H : Type*) (a b c m : ℕ) := (i : Index b c m) → Fin (size a i) → H

variable {K H ι : Type*} [Field K] [AddCommGroup H] [Module K H]
variable {a b c m : ℕ}

def slopePlane (f : FrameTuple H a b c m) (i : Index b c m) :=
  Submodule.span K (range (f i))

noncomputable def leftBlock (f : FrameTuple H a b c m) (i : Index b c m) :
    Submodule K (⋀[K]^(a+3) H) :=
  match i with
  | .inl _ => wedgePiece (slopePlane f i) (a+2)
  | .inr (.inl _) => ⊥
  | .inr (.inr _) => powerPiece (slopePlane f i) (a+3)

noncomputable def rightBlock (f : FrameTuple H a b c m) (i : Index b c m) :
    Submodule K (⋀[K]^(a+2) H) :=
  match i with
  | .inl _ => powerPiece (slopePlane f i) (a+2)
  | .inr (.inl _) => wedgePiece (slopePlane f i) (a+1)
  | .inr (.inr j) => auxPiece true (f (.inr (.inr j)))

/-- The two explicitly modelled child spaces for identical parent parameters. -/
noncomputable def left (f : FrameTuple H a b c m) := ⨆ i, leftBlock (K := K) f i
noncomputable def right (f : FrameTuple H a b c m) := ⨆ i, rightBlock (K := K) f i

def leftDegree (a : ℕ) {b c m : ℕ} : Index b c m → ℕ
  | .inr (.inr _) => a+3
  | _ => a+2

noncomputable def leftGenerator [Fintype ι] (B : Basis ι K H)
    (i : Index b c m) (j : ι) : (⋀[K]^(leftDegree a i) H) →ₗ[K] ⋀[K]^(a+3) H :=
  match i with
  | .inl _ => wedgeRight (a+2) (B j)
  | .inr (.inl _) => 0
  | .inr (.inr _) => LinearMap.id

def rightDegree (a : ℕ) {b c m : ℕ} : (Index b c m × Bool) → ℕ
  | (.inl _, _) => a+2
  | (.inr _, _) => a+1

def rightRow (a : ℕ) {b c m : ℕ} :
    (j : Index b c m × Bool) → Fin (rightDegree a j) → Fin (size a j.1)
  | (.inl _, _), i => i
  | (.inr (.inl _), _), i => i
  | (.inr (.inr _), z), i => standardPairRows a z i

noncomputable def rightGenerator [Fintype ι] (B : Basis ι K H)
    (i : Index b c m × Bool) (j : ι) : (⋀[K]^(rightDegree a i) H) →ₗ[K] ⋀[K]^(a+2) H :=
  match i with
  | (.inl _, _) => LinearMap.id
  | (.inr _, _) => wedgeRight (a+1) (B j)

variable [Fintype ι] [LinearOrder ι] [Nonempty ι]

theorem left_matrix_space (B : Basis ι K H)
    (x : (Σ i : Index b c m, Fin (size a i) × ι) → K) :
    let E := (B.exteriorPower (a+3)).equivFun
    colSpace (commonFrameMatrix (d := size a) (p := leftDegree a)
      B (fun i j => E.toLinearMap.comp (leftGenerator B i j))) x =
      (left (K := K) (fun i => frameAt B (fun j => x ⟨i,j⟩))).map E.toLinearMap := by
  dsimp only
  rw [colSpace_commonFrameMatrix, left, Submodule.map_iSup]
  apply iSup_congr
  intro i
  rcases i with i | i | i
  · simp only [leftGenerator, leftBlock, slopePlane, leftDegree]
    rw [wedgePiece_eq_iSup_wedgeRight B, Submodule.map_iSup]
    exact iSup_congr fun j => Submodule.map_comp _ _ _
  · simp only [leftDegree, leftGenerator, leftBlock, iSup_const, Submodule.map_bot]
    let U := powerPiece (Submodule.span K (range (frameAt B
      (fun t => x ⟨Sum.inr (Sum.inl i), t⟩)))) (a+2)
    change U.map (((B.exteriorPower (a+3)).equivFun.toLinearMap).comp
      (0 : (⋀[K]^(a+2) H) →ₗ[K] ⋀[K]^(a+3) H)) = ⊥
    simp
  · simp only [leftDegree, leftGenerator, leftBlock, slopePlane, iSup_const]
    rfl

theorem right_matrix_space (B : Basis ι K H)
    (x : (Σ i : Index b c m, Fin (size a i) × ι) → K) :
    let E := (B.exteriorPower (a+2)).equivFun
    colSpace (subframeMatrix (d := size a) (p := rightDegree a)
      B (fun i j => E.toLinearMap.comp (rightGenerator B i j)) Prod.fst (rightRow a)) x =
      (right (K := K) (fun i => frameAt B (fun j => x ⟨i,j⟩))).map E.toLinearMap := by
  dsimp only
  rw [colSpace_subframeMatrix, iSup_prod, right, Submodule.map_iSup]
  apply iSup_congr
  intro i
  let E := (B.exteriorPower (a+2)).equivFun
  let f := fun i : Index b c m => frameAt B (fun j => x ⟨i,j⟩)
  change (⨆ z : Bool, ⨆ j : ι,
    (powerPiece (Submodule.span K (range (f i ∘ rightRow a (i,z)))) (rightDegree a (i,z))).map
      (E.toLinearMap.comp (rightGenerator B (i,z) j))) = (rightBlock f i).map E.toLinearMap
  rcases i with i | i | i
  · let U := slopePlane (K := K) f (.inl i)
    change (⨆ _ : Bool, ⨆ _ : ι, (powerPiece U (a+2)).map E.toLinearMap) =
      (powerPiece U (a+2)).map E.toLinearMap
    simp
  · let U := slopePlane (K := K) f (.inr (.inl i))
    change (⨆ _ : Bool, ⨆ j : ι, (powerPiece U (a+1)).map
        (E.toLinearMap.comp (wedgeRight (a+1) (B j)))) =
      (wedgePiece U (a+1)).map E.toLinearMap
    rw [iSup_const, wedgePiece_eq_iSup_wedgeRight B, Submodule.map_iSup]
    exact iSup_congr fun j => Submodule.map_comp _ _ _
  · let U (z : Bool) := auxPlane (K := K) (f (.inr (.inr i))) z
    change (⨆ z : Bool, ⨆ j : ι, (powerPiece (U z) (a+1)).map
      (E.toLinearMap.comp (wedgeRight (a+1) (B j)))) =
      ((wedgePiece (U false) (a+1)) ⊔ wedgePiece (U true) (a+1)).map E.toLinearMap
    have he (z : Bool) : (⨆ j : ι, (powerPiece (U z) (a+1)).map
        (E.toLinearMap.comp (wedgeRight (a+1) (B j)))) =
        (wedgePiece (U z) (a+1)).map E.toLinearMap := by
      rw [wedgePiece_eq_iSup_wedgeRight B, Submodule.map_iSup]
      exact iSup_congr fun j => Submodule.map_comp _ _ _
    simp_rw [he]
    rw [iSup_bool_eq, Submodule.map_sup, sup_comm]

variable [FiniteDimensional K H] [Infinite K]

omit [FiniteDimensional K H] in
/-- The two ranks hold on a common tuple of full frames, from independent
witnesses in the same literal frame space. -/
theorem shared_frames (B : Basis ι K H) (ha : a+3 ≤ Fintype.card ι)
    {l r : ℕ} (hL : ∃ f : FrameTuple H a b c m, l ≤ finrank K (left (K := K) f))
    (hR : ∃ f : FrameTuple H a b c m, r ≤ finrank K (right (K := K) f)) :
    ∃ f : FrameTuple H a b c m, (∀ i, LinearIndependent K (f i)) ∧
      l ≤ finrank K (left (K := K) f) ∧ r ≤ finrank K (right (K := K) f) := by
  let E := (B.exteriorPower (a+3)).equivFun
  let E' := (B.exteriorPower (a+2)).equivFun
  let A := commonFrameMatrix (I := Index b c m) (d := size a) (p := leftDegree a)
    B (fun i j => E.toLinearMap.comp (leftGenerator B i j))
  let C := subframeMatrix (I := Index b c m) (d := size a) (p := rightDegree a)
    B (fun i j => E'.toLinearMap.comp (rightGenerator B i j)) Prod.fst (rightRow a)
  let f (x : (Σ i : Index b c m, Fin (size a i) × ι) → K) : FrameTuple H a b c m :=
    fun i => frameAt B (fun j => x ⟨i,j⟩)
  have hA (x : (Σ i : Index b c m, Fin (size a i) × ι) → K) :
      ((A.map (eval x)).rank) = finrank K (left (K := K) (f x)) := by
    rw [← finrank_colSpace, left_matrix_space, E.finrank_map_eq]
  have hC (x : (Σ i : Index b c m, Fin (size a i) × ι) → K) :
      ((C.map (eval x)).rank) = finrank K (right (K := K) (f x)) := by
    rw [← finrank_colSpace, right_matrix_space, E'.finrank_map_eq]
  obtain ⟨u,hu⟩ := hL
  obtain ⟨v,hv⟩ := hR
  obtain ⟨x,hx⟩ := commonFrameAt_surjective B u
  obtain ⟨y,hy⟩ := commonFrameAt_surjective B v
  change f x = u at hx
  change f y = v at hy
  have hl : l ≤ (A.map (eval x)).rank := by rwa [hA,hx]
  have hr : r ≤ (C.map (eval y)).rank := by rwa [hC,hy]
  have hg : ∀ i : Index b c m, size a i ≤ Fintype.card ι := by
    rintro (i|i|i) <;> simp only [size] <;> omega
  obtain ⟨z,hz,hzL,hzR⟩ := ((generic_commonFullFrames B hg).and
    ((generic_rank_ge A hl).and (generic_rank_ge C hr))).exists
  rw [hA] at hzL
  rw [hC] at hzR
  exact ⟨f z,hz,hzL,hzR⟩

/-- The two actual outside planes use the same flag, with the second translated by the spare row. -/
noncomputable def parentPlane (f : FrameTuple H a b c m) :
    Fin b ⊕ Fin c ⊕ (Fin m × Bool) → Submodule K (H × K)
  | .inl i => (slopePlane f (.inl i)).map (LinearMap.inl K H K)
  | .inr (.inl i) => outside (slopePlane f (.inr (.inl i))) 0
  | .inr (.inr (i,s)) => outside (auxPlane (f (.inr (.inr i))) s)
      (if s then f (.inr (.inr i)) (Fin.last (a+2)) else 0)

noncomputable def splitBlock (f : FrameTuple H a b c m) (i : Index b c m) :
    Submodule K ((⋀[K]^(a+3) H) × (⋀[K]^(a+2) H)) :=
  match i with
  | .inr (.inr j) =>
    let v := f (.inr (.inr j))
    pairSpan (wedgePiece (auxPlane v false) (a+1)) (wedgePiece (auxPlane v true) (a+1))
      (wedgeRight (a+2) (v (Fin.last (a+2))))
  | _ => (leftBlock f i).prod (rightBlock f i)

omit [Infinite K] in
/-- Split coordinates for the cone part, including the transferred line of each pair. -/
theorem parent_geometry (f : FrameTuple H a b c m) (hf : ∀ i, LinearIndependent K (f i)) :
    let S := ⨆ i, splitBlock (K := K) f i
    (∀ j, finrank K (parentPlane (K := K) f j) = a+2) ∧
    left (K := K) f ≤ leftTrace S ∧ right (K := K) f = rightTrace S ∧
    (⨆ j, wedgePiece (parentPlane (K := K) f j) (a+2)) = S.map (join (a+2)) := by
  have hdim (i : Index b c m) : finrank K (slopePlane (K := K) f i) = size a i :=
    (finrank_span_eq_card (hf i)).trans (Fintype.card_fin _)
  constructor
  · rintro (i|i|⟨i,s⟩)
    · exact (Submodule.equivMapOfInjective (LinearMap.inl K H K) LinearMap.inl_injective
        (slopePlane (K := K) f (.inl i))).finrank_eq.symm.trans (hdim (.inl i))
    · change finrank K (outside (slopePlane f (.inr (.inl i))) 0) = _
      exact (finrank_outside _ _).trans (congrArg (· + 1) (hdim (.inr (.inl i))))
    · change finrank K (outside (auxPlane (f (.inr (.inr i))) s) _) = _
      exact (finrank_outside _ _).trans (congrArg (· + 1) (auxPlane_dim _ (hf _) s))
  have hu : (standardPairSupport a false ∪ standardPairSupport a true).card = a+2 := by
    simp [standardPairSupport_union]
  have ht : Fin.last (a+2) ∉ standardPairSupport a false ∪ standardPairSupport a true := by
    simp [standardPairSupport_union]
  have hp (i : Fin m) :=
    paired_cone_of_frame (f (.inr (.inr i))) (hf _) _ _
      (standardPairSupport_card a false) (standardPairSupport_card a true) hu ht
  have hl (i : Index b c m) : leftBlock (K := K) f i ≤ leftTrace (splitBlock f i) := by
    rcases i with i | i | i
    · change _ ≤ ((leftBlock f (.inl i)).prod (rightBlock f (.inl i))).comap (LinearMap.inl K _ _)
      rw [Submodule.prod_comap_inl]
    · exact bot_le
    · have he := paired_cone_radial_of_frame (f (.inr (.inr i))) (hf _) _ _
        (standardPairSupport_card a false) (standardPairSupport_card a true) hu ht
      have hfull : insert (Fin.last (a+2)) (standardPairSupport a false ∪ standardPairSupport a true) =
          Finset.univ := by simp [standardPairSupport_union]
      dsimp only at he
      rw [hfull, Finset.coe_univ, Set.image_univ, ← auxPlane_image, ← auxPlane_image] at he
      exact he.ge
  have hr (i : Index b c m) : rightBlock (K := K) f i = rightTrace (splitBlock f i) := by
    rcases i with i | i | i
    · change _ = ((leftBlock f (.inl i)).prod (rightBlock f (.inl i))).map (LinearMap.snd K _ _)
      rw [Submodule.prod_map_snd]
    · change _ = ((leftBlock f (.inr (.inl i))).prod (rightBlock f (.inr (.inl i)))).map
        (LinearMap.snd K _ _)
      rw [Submodule.prod_map_snd]
    · exact (rightTrace_pair _ _ _).symm
  let S := ⨆ i, splitBlock (K := K) f i
  have hL : left (K := K) f ≤ leftTrace S :=
    iSup_le fun i => (hl i).trans (Submodule.comap_mono (le_iSup _ i))
  have hR : right (K := K) f = rightTrace S := by
    rw [right, rightTrace, Submodule.map_iSup]
    exact iSup_congr hr
  have hs : (⨆ j, wedgePiece (parentPlane (K := K) f j) (a+2)) = S.map (join (a+2)) := by
    rw [show S = ⨆ i, splitBlock (K := K) f i from rfl, Submodule.map_iSup]
    simp only [iSup_sum, iSup_prod]
    have h1 (i : Fin b) : wedgePiece (parentPlane (K := K) f (.inl i)) (a+2) =
        (splitBlock f (.inl i)).map (join (a+2)) :=
      ordinary_inside_template _ _
    have h2 (i : Fin c) : wedgePiece (parentPlane (K := K) f (.inr (.inl i))) (a+2) =
        (splitBlock f (.inr (.inl i))).map (join (a+2)) :=
      ordinary_outside_cone_template _ _ (by rw [hdim]; simp [size])
    have h3 (i : Fin m) : (⨆ s, wedgePiece (parentPlane (K := K) f (.inr (.inr (i,s)))) (a+2)) =
        (splitBlock f (.inr (.inr i))).map (join (a+2)) := by
      rw [iSup_bool_eq, sup_comm]
      have he := (hp i).1
      simp only [parentPlane, splitBlock, Bool.false_eq_true, ite_false, ite_true, auxPlane_image]
      exact he
    rw [iSup_congr h1, iSup_congr h2, iSup_congr h3]
  exact ⟨hL,hR,hs⟩

omit [Infinite K] in
theorem parent_rank (f : FrameTuple H a b c m) (hf : ∀ i, LinearIndependent K (f i)) :
    (∀ j, finrank K (parentPlane (K := K) f j) = a+2) ∧
    finrank K (left (K := K) f) + finrank K (right (K := K) f) ≤
      finrank K ↥(⨆ j, wedgePiece (parentPlane (K := K) f j) (a+2)) := by
  obtain ⟨hd,hL,hR,hs⟩ := parent_geometry (K := K) f hf
  refine ⟨hd,?_⟩
  rw [hs, ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
    finrank_trace, hR]
  exact Nat.add_le_add_right (Submodule.finrank_mono hL) _

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Infinite K] in
theorem frame_of_plane {U : Submodule K H} {d : ℕ} (hd : finrank K U = d) :
    ∃ f : Fin d → H, Submodule.span K (range f) = U := by
  let e := finBasisOfFinrankEq K U hd
  refine ⟨U.subtype ∘ e,?_⟩
  rw [range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_top, Submodule.range_subtype]

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Infinite K] in
theorem left_witness (B : Fin b → Submodule K H) (hB : ∀ i, finrank K (B i) = a+2)
    {l : ℕ} (hr : finrank K ↥(⨆ i, wedgePiece (B i) (a+2)) + m = l)
    (hc : l ≤ finrank K (⋀[K]^(a+3) H)) :
    ∃ f : FrameTuple H a b c m, l ≤ finrank K (left (K := K) f) := by
  let S := ⨆ i, wedgePiece (B i) (a+2)
  obtain ⟨U,hU,hu⟩ := exists_radial_extension (r := m) S (by exact hr.trans_le hc)
  choose u hu' using fun i => frame_of_plane (hU i)
  choose v hv using fun i => frame_of_plane (hB i)
  let f : FrameTuple H a b c m := fun i => match i with
    | .inl j => v j
    | .inr (.inl _) => 0
    | .inr (.inr j) => u j
  have hleft : left (K := K) f = S ⊔ ⨆ i, powerPiece (U i) (a+3) := by
    unfold left
    simp only [iSup_sum]
    change (⨆ i, wedgePiece (Submodule.span K (range (v i))) (a+2)) ⊔
      ((⨆ _ : Fin c, (⊥ : Submodule K (⋀[K]^(a+3) H))) ⊔
        ⨆ i, powerPiece (Submodule.span K (range (u i))) (a+3)) = _
    simp only [hv, hu', iSup_bot, bot_sup_eq, S]
  refine ⟨f,?_⟩
  rw [hleft,hu]
  exact hr.ge

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Infinite K] in
theorem right_witness (A : Fin c → Submodule K H) (hA : ∀ i, finrank K (A i) = a+1)
    (X Y : Fin m → Submodule K H)
    (hXY : ∀ i, finrank K (X i) = a+1 ∧ finrank K (Y i) = a+1 ∧ finrank K ↥(X i ⊓ Y i) = a)
    (hn : a+3 ≤ finrank K H) {r : ℕ}
    (hr : r ≤ finrank K ↥((⨆ i, wedgePiece (A i) (a+1)) ⊔
      ⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1)) + b)
    (hcap : r ≤ finrank K (⋀[K]^(a+2) H)) :
    ∃ f : FrameTuple H a b c m, r ≤ finrank K (right (K := K) f) := by
  let S := (⨆ i, wedgePiece (A i) (a+1)) ⊔ ⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1)
  let z := r - finrank K S
  have hz : z ≤ b := by change r ≤ finrank K S + b at hr; omega
  have hcap' : finrank K S + z ≤ finrank K (⋀[K]^(a+2) H) := by
    have hle := Submodule.finrank_le S
    change finrank K S ≤ finrank K (⋀[K]^(a+2) H) at hle
    dsimp [z]
    omega
  obtain ⟨U,hU,hu⟩ := exists_radial_extension (r := z) S hcap'
  choose u hu' using fun i => frame_of_plane (hU i)
  choose v hv using fun i => frame_of_plane (hA i)
  choose w _ hx hy using fun i => exists_pairedFrame_of_right_flag (hXY i).1
    (hXY i).2.1 (hXY i).2.2 (by omega : a+2 < finrank K H)
  let f : FrameTuple H a b c m := fun i => match i with
    | .inl j => if hj : j.val < z then u ⟨j.val,hj⟩ else 0
    | .inr (.inl j) => v j
    | .inr (.inr j) => w j
  have haux (i : Fin m) : auxPiece (K := K) true (w i) =
      wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1) := by
    unfold auxPiece
    rw [auxPlane_image, auxPlane_image, hx, hy]
  have hright : right (K := K) f =
      (⨆ j : Fin b, powerPiece (slopePlane (K := K) f (.inl j)) (a+2)) ⊔ S := by
    unfold right
    simp only [iSup_sum]
    change _ ⊔ ((⨆ i, wedgePiece (Submodule.span K (range (v i))) (a+1)) ⊔
      (⨆ i, auxPiece (K := K) true (w i))) = _
    simp only [hv,haux,S]
    rfl
  have hsub (i : Fin z) : U i = slopePlane (K := K) f (.inl (i.castLE hz)) := by
    change U i = Submodule.span K (range (if hi : i.val < z then u ⟨i.val,hi⟩ else 0))
    rw [dite_eq_left i.isLt]
    exact (hu' i).symm
  have hle : (S ⊔ ⨆ i, powerPiece (U i) (a+2)) ≤ right (K := K) f := by
    rw [hright]
    refine sup_le le_sup_right (iSup_le fun i => ?_)
    rw [hsub i]
    exact (le_iSup (fun j : Fin b => powerPiece (slopePlane (K := K) f (.inl j)) (a+2))
      (i.castLE hz)).trans le_sup_left
  refine ⟨f,?_⟩
  have he : r ≤ finrank K S + z := by dsimp [z]; omega
  exact he.trans (hu.symm.le.trans (Submodule.finrank_mono hle))

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] in
/-- Realize the prescribed right rank together with the full left rank at one parent order. -/
theorem order_of_children {h c r : ℕ} (hh : 3 ≤ h)
    (ih : Interpolates K (a+3) (h-1))
    (A : Fin c → Submodule K (ExteriorSquare.Coord K (a+3+h-1)))
    (X Y : Fin (pairCount (a+3) h) → Submodule K (ExteriorSquare.Coord K (a+3+h-1)))
    (hA : ∀ i, finrank K (A i) = a+1)
    (hXY : ∀ i, finrank K (X i) = a+1 ∧ finrank K (Y i) = a+1 ∧
      finrank K ↥(X i ⊓ Y i) = a)
    (hr : r ≤ finrank K ↥((⨆ i, wedgePiece (A i) (a+1)) ⊔
      ⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1)) + insideCount (a+3) h)
    (hcap : r ≤ rightDim (a+3) h) :
    ∃ W : Fin (c+(insideCount (a+3) h+2*pairCount (a+3) h)) →
        Submodule K (ExteriorSquare.Coord K (a+3+h)),
      (∀ i, finrank K (W i) = a+2) ∧
      leftDim (a+3) h + r ≤ finrank K ↥(⨆ i, cone (a+3) (W i)) := by
  let n := a+3+h-1
  let H := ExteriorSquare.Coord K n
  let b := insideCount (a+3) h
  let m := pairCount (a+3) h
  unfold Interpolates at ih
  rw [show a+3+(h-1) = n by dsimp [n]; omega] at ih
  obtain ⟨B,hB,hBr⟩ := ih b
  have hn : a+3 ≤ n := by dsimp [n]; omega
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hL : finrank K (⋀[K]^(a+3) H) = leftDim (a+3) h := by
    rw [exteriorPower.finrank_eq, ExteriorSquare.finrank_coord]
    rfl
  have hR : finrank K (⋀[K]^(a+2) H) = rightDim (a+3) h := by
    rw [exteriorPower.finrank_eq, ExteriorSquare.finrank_coord]
    rfl
  rw [ExteriorSquare.finrank_coord, show n-(a+3-1) = h by dsimp [n]; omega] at hBr
  have hrem : b*h+m = leftDim (a+3) h := inside_remainder _ _
  rw [min_eq_left (show b*h ≤ n.choose (a+3) from Nat.le.intro hrem)] at hBr
  change finrank K ↥(⨆ i : Fin b, cone (a+3) (B i)) = b*h at hBr
  have heq : (⨆ i : Fin b, wedgePiece (B i) (a+2)) = ⨆ i : Fin b, cone (a+3) (B i) :=
    iSup_congr fun i => (degreeFiltration_succ (B i) (a+2)).symm
  have hBr' : finrank K ↥(⨆ i : Fin b, wedgePiece (B i) (a+2)) = b*h :=
    (congrArg (fun S : Submodule K (⋀[K]^(a+3) H) => finrank K S) heq).trans hBr
  obtain ⟨f,hf,hl,hr'⟩ := shared_frames (Pi.basisFun K (Fin n)) (by simpa using hn)
    (left_witness (c := c) (m := m) B hB (by rw [hBr']; exact hrem) hL.ge)
    (right_witness A hA X Y hXY (by rw [ExteriorSquare.finrank_coord]; exact hn) hr (hcap.trans hR.ge))
  obtain ⟨hP,hPr⟩ := parent_rank f hf
  let e : (H × K) ≃ₗ[K] ExteriorSquare.Coord K (a+3+h) :=
    (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
      rw [Module.finrank_prod, ExteriorSquare.finrank_coord, Module.finrank_self,
        ExteriorSquare.finrank_coord]
      dsimp [n]
      omega)).some
  let J := Fin b ⊕ Fin c ⊕ (Fin m × Bool)
  let ix : Fin (c+(b+2*m)) ≃ J :=
    (finCongr (show c+(b+2*m) = Fintype.card J by
      simp [J, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]
      omega)).trans (Fintype.equivFin J).symm
  let P := parentPlane (K := K) f
  refine ⟨fun i => (P (ix i)).map e.toLinearMap, fun i =>
    (e.finrank_map_eq _).trans (hP (ix i)), ?_⟩
  have hmap : (⨆ i, cone (a+3) ((P (ix i)).map e.toLinearMap)) =
      (⨆ j, wedgePiece (P j) (a+2)).map (exteriorPower.map (a+3) e.toLinearMap) := by
    rw [Submodule.map_iSup, ← ix.surjective.iSup_comp]
    exact iSup_congr fun i => (degreeFiltration_succ ((P (ix i)).map e.toLinearMap) (a+2)).trans
      (RankCertificate.map_wedgePiece_equiv e (P (ix i)) (a+2)).symm
  rw [hmap, ← (Submodule.equivMapOfInjective _
    (exteriorPower.map_injective_field (n := a+3) e.injective) _).finrank_eq]
  exact (Nat.add_le_add hl hr').trans hPr

end
end PureCone.HyperplaneStep

namespace PureCone

@[expose] public section

variable {K : Type*} [Field K] [Infinite K]

set_option maxHeartbeats 800000 in
/-- The concrete hyperplane step, including both critical orders. -/
theorem critical_of_hyperplane {q h : ℕ} (hq : 4 ≤ q) (hh : 3 ≤ h) (ha : Admissible q h)
    (ih : Interpolates K q (h-1)) (aux : AuxiliaryIndependent K q h) :
    CriticalWitnesses K q h := by
  obtain ⟨a,rfl⟩ : ∃ a, q = a+3 := ⟨q-3, by omega⟩
  let q := a+3
  let H := ExteriorSquare.Coord K (q+h-1)
  let c := outsideCount q h
  let b := insideCount q h
  let m := pairCount q h
  let P := projectedBudget q h
  let L := leftDim q h
  let R := rightDim q h
  obtain ⟨A,X,Y,hA,hXY,hr⟩ := aux
  have hcone (U : Submodule K H) : cone (q-1) U = wedgePiece U (a+1) :=
    degreeFiltration_succ U (a+1)
  let T := ⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1)
  have heq : ((⨆ i, cone (q-1) (A i)) ⊔ ⨆ i, cone (q-1) (X i) ⊔ cone (q-1) (Y i)) =
      ((⨆ i, wedgePiece (A i) (a+1)) ⊔ T) := by
    exact congrArg₂ (· ⊔ ·) (iSup_congr fun i => hcone (A i))
      (iSup_congr fun i => congrArg₂ (· ⊔ ·) (hcone (X i)) (hcone (Y i)))
  have hr' : finrank K ↥((⨆ i, wedgePiece (A i) (a+1)) ⊔ T) = P :=
    (congrArg (fun S : Submodule K (⋀[K]^(a+2) H) => finrank K S) heq).symm.trans hr
  have hpos : 0 < q := by dsimp [q]; omega
  have hb : P+b = R+overshoot q h := budget_eq hpos ha
  have ho : c+(b+2*m) = upper q h := Nat.sub_add_cancel (ha.trans (lower_le_upper q h))
  obtain ⟨U,hU,hu⟩ := HyperplaneStep.order_of_children hh ih A X Y hA hXY
    (r := R) (by change R ≤ finrank K ↥((⨆ i, wedgePiece (A i) (a+1)) ⊔ T)+b
                 rw [hr',hb]; omega) le_rfl
  have huu : ∃ W : Fin (upper q h) → Submodule K (ExteriorSquare.Coord K (q+h)),
      (∀ i, finrank K (W i) = q-1) ∧ ambientDim q h ≤ finrank K ↥(⨆ i, cone q (W i)) := by
    let e := finCongr ho.symm
    refine ⟨U ∘ e, fun i => hU _, ?_⟩
    change ambientDim q h ≤ finrank K ↥(⨆ i, cone q (U (e i)))
    rw [e.surjective.iSup_comp (fun i => cone q (U i)), pascal hpos]
    exact hu
  refine ⟨?_, huu⟩
  by_cases hz : overshoot q h = 0
  · rw [lower_eq_upper_of_overshoot_zero hz, upper_mul_eq, hz, add_zero]
    exact huu
  · have hovers : 0 < overshoot q h := Nat.pos_of_ne_zero hz
    have hc : 0 < c := outsideCount_pos ha hovers
    obtain ⟨c',hc'⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
    let e := finCongr hc'.symm
    let A' (i : Fin c') := A (e (i.castAdd 1))
    let Z := wedgePiece (A (e ((0 : Fin 1).natAdd c'))) (a+1)
    let S := (⨆ i, wedgePiece (A' i) (a+1)) ⊔ T
    have hS : ((⨆ i, wedgePiece (A i) (a+1)) ⊔ T) = S ⊔ Z := by
      rw [← e.surjective.iSup_comp (fun i => wedgePiece (A i) (a+1)),
        iSup_partition (r := c') (s := 1)]
      rw [show (⨆ i : Fin 1, wedgePiece (A (e (i.natAdd c'))) (a+1)) = Z from iSup_unique _]
      exact sup_right_comm ..
    have hzdim : finrank K Z = h+1 := by
      have hd : finrank K (A (e ((0 : Fin 1).natAdd c'))) = a+1 := hA _
      exact (finrank_cone _ hd).trans (by rw [ExteriorSquare.finrank_coord]; omega)
    have hle := Submodule.finrank_sup_add_finrank_inf_eq S Z
    have hsz : finrank K ↥(S ⊔ Z) = P :=
      (congrArg (fun U : Submodule K (⋀[K]^(a+2) H) => finrank K U) hS).symm.trans hr'
    rw [hsz] at hle
    obtain ⟨hsum,hcap⟩ := lower_projected_budget hpos ha hovers
    have hneed : P+b-(h+1) ≤ finrank K S+b := by omega
    obtain ⟨W,hW,hw⟩ := HyperplaneStep.order_of_children hh ih A' X Y (fun i => hA _) hXY
      hneed hcap.le
    have hcount : c'+(b+2*m) = lower q h := by
      have hh' := lower_add_one_eq_upper_of_overshoot_pos hovers
      omega
    let j := finCongr hcount.symm
    refine ⟨W ∘ j, fun i => hW _, ?_⟩
    change lower q h*(h+1) ≤ finrank K ↥(⨆ i, cone q (W (j i)))
    rw [j.surjective.iSup_comp (fun i => cone q (W i)), ← hsum, add_comm]
    exact hw

/-- All heights and orders in degree at least four, from the finite auxiliary states. -/
theorem interpolates_of_finite_auxiliary
    (finite : ∀ q h, (q,h) ∈ witnessStates → AuxiliaryIndependent K q h) :
    ∀ q h, 4 ≤ q → Interpolates K q h :=
  interpolates_of_hyperplane (fun _ _ => auxiliary_of_sharp) finite
    (fun _ _ => critical_of_hyperplane)

end
end PureCone
