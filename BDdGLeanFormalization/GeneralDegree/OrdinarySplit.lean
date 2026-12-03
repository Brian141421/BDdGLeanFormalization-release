module

public import BDdGLeanFormalization.GeneralDegree.CommonFrames

/-! # Ordinary hyperplane splits with concrete independent frames -/

open Module Set MvPolynomial PolynomialRank exteriorPower exteriorPower.Hyperplane
open scoped Classical

namespace BDD.GeneralDegree

@[expose] public section

variable {K H ι : Type*} [Field K] [AddCommGroup H] [Module K H]

theorem graphSum_zero_eq_prod {L R : Type*}
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
    (L₀ : Submodule K L) (R₀ : Submodule K R) :
    GraphTransfer.graphSum L₀ R₀.subtype 0 = L₀.prod R₀ := by
  rw [GraphTransfer.graphSum, LinearMap.prod_eq_sup_map]
  congr 1
  have he : ((0 : R₀ →ₗ[K] L).prod R₀.subtype) =
      (LinearMap.inr K L R).comp R₀.subtype := by
    ext x <;> rfl
  rw [he, LinearMap.range_comp, Submodule.range_subtype]

/-- Inside planes give an exact direct product in the two exterior degrees. -/
theorem ordinary_inside_template (k : ℕ) (W : Submodule K H) :
    wedgePiece (W.map (LinearMap.inl K H K)) k =
      ((wedgePiece W k).prod (powerPiece W k)).map (join k) := by
  rw [wedgePiece_inside, graphSum_zero_eq_prod]

/-- Planes through the extra coordinate give another exact direct product. -/
theorem ordinary_outside_template (k : ℕ) (W : Submodule K H) :
    wedgePiece (outside W 0) (k+1) =
      ((wedgePiece W (k+1)).prod (wedgePiece W k)).map (join (k+1)) := by
  rw [wedgePiece_outside, wedgeRight_zero]
  exact congrArg (Submodule.map (join (k+1))) (graphSum_zero_eq_prod _ _)

/-- When the outside block is a cone, its left trace is zero. -/
theorem ordinary_outside_cone_template [FiniteDimensional K H]
    (k : ℕ) (W : Submodule K H) (hW : finrank K W < k+1) :
    wedgePiece (outside W 0) (k+1) =
      ((⊥ : Submodule K (⋀[K]^(k+2) H)).prod (wedgePiece W k)).map (join (k+1)) := by
  rw [wedgePiece_outside_of_finrank_lt W 0 k hW, wedgeRight_zero]
  exact congrArg (Submodule.map (join (k+1))) (graphSum_zero_eq_prod _ _)

/-- The four frame types in the ordinary split. -/
inductive OrdinaryBlock
  | insideTangent | outsideTangent | insideCone | outsideCone

/-- Frame length in the hyperplane, in ambient exterior degree `k+2`. -/
def OrdinaryBlock.length (k : ℕ) : OrdinaryBlock → ℕ
  | .insideTangent => k+2
  | .outsideTangent | .insideCone => k+1
  | .outsideCone => k

/-- Whether the ambient plane lies inside the hyperplane. -/
def OrdinaryBlock.inside : OrdinaryBlock → Bool
  | .insideTangent | .insideCone => true
  | .outsideTangent | .outsideCone => false

/-- Exterior generators of the left trace of an ordinary block. -/
noncomputable def OrdinaryBlock.left (k : ℕ) (W : Submodule K H) : Submodule K (⋀[K]^(k+2) H) :=
  wedgePiece W (k+1)

/-- Exterior generators of the right image of an ordinary block. -/
noncomputable def OrdinaryBlock.right (k : ℕ) (t : OrdinaryBlock)
    (W : Submodule K H) : Submodule K (⋀[K]^(k+1) H) :=
  if t.inside then powerPiece W (k+1) else wedgePiece W k

/-- The plane underlying an ambient block. Outside planes contain the extra
coordinate. -/
def OrdinaryBlock.parentPlane (t : OrdinaryBlock) (W : Submodule K H) :
    Submodule K (H × K) :=
  if t.inside then W.map (LinearMap.inl K H K) else outside W 0

/-- The actual ambient wedge piece associated to a specialized frame. -/
noncomputable def OrdinaryBlock.parent (k : ℕ) (t : OrdinaryBlock)
    (W : Submodule K H) : Submodule K (⋀[K]^(k+2) (H × K)) :=
  wedgePiece (t.parentPlane W) (k+1)

theorem OrdinaryBlock.finrank_parentPlane [FiniteDimensional K H] (k : ℕ)
    (t : OrdinaryBlock) {W : Submodule K H} (hw : finrank K W = t.length k) :
    finrank K (t.parentPlane W) =
      match t with
      | .insideTangent | .outsideTangent => k+2
      | .insideCone | .outsideCone => k+1 := by
  cases t
  · change finrank K (W.map (LinearMap.inl K H K)) = k+2
    exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective W).finrank_eq.symm.trans hw
  · change finrank K (outside W 0) = k+2
    rw [finrank_outside, hw]
    rfl
  · change finrank K (W.map (LinearMap.inl K H K)) = k+1
    exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective W).finrank_eq.symm.trans hw
  · change finrank K (outside W 0) = k+1
    rw [finrank_outside, hw]
    rfl

theorem OrdinaryBlock.parent_eq (k : ℕ) (t : OrdinaryBlock) (W : Submodule K H) :
    t.parent k W = ((OrdinaryBlock.left k W).prod (t.right k W)).map (join (k+1)) := by
  cases t <;> simp only [parent, parentPlane, left, inside, right, Bool.false_eq_true,
    ite_true, ite_false]
  · exact ordinary_inside_template _ _
  · exact ordinary_outside_template _ _
  · exact ordinary_inside_template _ _
  · exact ordinary_outside_template _ _

theorem iSup_prod_eq {I L R : Type*}
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
    (A : I → Submodule K L) (B : I → Submodule K R) :
    (⨆ i, (A i).prod (B i)) = (⨆ i, A i).prod (⨆ i, B i) := by
  simp_rw [LinearMap.prod_eq_sup_map, Submodule.map_iSup]
  exact iSup_sup_eq

/-- Exact trace and quotient decomposition for an arbitrary tuple of four-type
blocks. The same hyperplane frame occurs on both sides. -/
theorem ordinary_split_span {I : Type*} (k : ℕ) (tag : I → OrdinaryBlock)
    (W : I → Submodule K H) :
    (⨆ i, (tag i).parent k (W i)) =
      ((⨆ i, OrdinaryBlock.left k (W i)).prod (⨆ i, (tag i).right k (W i))).map
        (join (k+1)) := by
  simp_rw [OrdinaryBlock.parent_eq, ← Submodule.map_iSup, iSup_prod_eq]

/-- Every tuple of the required dimensions has full-frame representatives.
In particular either child's independently specified tuple lifts to the same
unrestricted frame space. -/
theorem exists_ordinaryFrames_of_planes [FiniteDimensional K H] {I : Type*}
    (k : ℕ) (tag : I → OrdinaryBlock) (W : I → Submodule K H)
    (hd : ∀ i, finrank K (W i) = (tag i).length k) :
    ∃ f : ∀ i, Fin ((tag i).length k) → H,
      (∀ i, LinearIndependent K (f i)) ∧
        (∀ i, Submodule.span K (Set.range (f i)) = W i) := by
  let F i := finBasisOfFinrankEq K (W i) (hd i)
  let f i := (W i).subtype ∘ F i
  refine ⟨f, fun i => (F i).linearIndependent.map' (W i).subtype (by simp), fun i => ?_⟩
  rw [show f i = _ from rfl, Set.range_comp, ← Submodule.map_span, Basis.span_eq,
    Submodule.map_top, Submodule.range_subtype]

section Polynomial

variable [FiniteDimensional K H] [Infinite K] [Fintype ι] [LinearOrder ι]
  {I : Type*} [Fintype I]

noncomputable def ordinaryFrameSpan (k : ℕ) (tag : I → OrdinaryBlock)
    (f : ∀ i, Fin ((tag i).length k) → H) : I → Submodule K H :=
  fun i => Submodule.span K (Set.range (f i))

omit [FiniteDimensional K H] [Infinite K] in
theorem generic_frame_sum_rank {J : Type*} [Fintype J] {d p : I → ℕ}
    {c : I → Type*} [∀ i, Fintype (c i)] (b : Basis ι K H)
    (D : ∀ i, c i → (⋀[K]^(p i) H) →ₗ[K] (J → K)) {r : ℕ}
    (witness : ∃ f : ∀ i, Fin (d i) → H,
      r ≤ finrank K ↥(⨆ i, ⨆ j : c i,
        (powerPiece (Submodule.span K (Set.range (f i))) (p i)).map (D i j))) :
    Generic (fun x : (Σ i, Fin (d i) × ι) → K =>
      r ≤ finrank K ↥(⨆ i, ⨆ j : c i, (powerPiece (Submodule.span K
        (Set.range (frameAt b (s := d i) (fun t => x ⟨i,t⟩)))) (p i)).map (D i j))) := by
  obtain ⟨f,hf⟩ := witness
  obtain ⟨x,hx⟩ := commonFrameAt_surjective b f
  beta_reduce at hx
  have he (y : (Σ i, Fin (d i) × ι) → K) :=
    colSpace_commonFrameMatrix b D y
  have hr : r ≤ ((commonFrameMatrix b D).map (eval x)).rank := by
    rw [Matrix.rank_eq_finrank_span_cols,
      show Submodule.span K _ = colSpace (commonFrameMatrix b D) x from rfl, he]
    have heq := congrArg (fun g : ∀ i, Fin (d i) → H =>
      finrank K ↥(⨆ i, ⨆ j : c i,
        (powerPiece (Submodule.span K (Set.range (g i))) (p i)).map (D i j))) hx
    exact heq.symm ▸ hf
  apply (generic_rank_ge _ hr).mono
  intro y hy
  rwa [Matrix.rank_eq_finrank_span_cols,
    show Submodule.span K _ = colSpace (commonFrameMatrix b D) y from rfl, he] at hy

private def rightColumns (t : OrdinaryBlock) (ι : Type*) : Type _ :=
  match t with
  | .insideTangent | .insideCone => PUnit
  | .outsideTangent | .outsideCone => ι

private instance (t : OrdinaryBlock) : Fintype (rightColumns t ι) := by
  cases t <;> unfold rightColumns <;> infer_instance

private def rightDegree (k : ℕ) (t : OrdinaryBlock) : ℕ :=
  if t.inside then k+1 else k

private noncomputable def rightGenerator (b : Basis ι K H) (k : ℕ)
    (t : OrdinaryBlock) : rightColumns t ι → (⋀[K]^(rightDegree k t) H) →ₗ[K] (⋀[K]^(k+1) H) :=
  match t with
  | .insideTangent | .insideCone => fun _ => LinearMap.id
  | .outsideTangent | .outsideCone => fun j => wedgeRight k (b j)

omit [FiniteDimensional K H] [Infinite K] [LinearOrder ι] in
private theorem iSup_rightGenerator (b : Basis ι K H) (k : ℕ) (t : OrdinaryBlock)
    (W : Submodule K H) :
    (⨆ j : rightColumns t ι,
      (powerPiece W (rightDegree k t)).map (rightGenerator b k t j)) = t.right k W := by
  cases t <;> simp [rightColumns, rightDegree, rightGenerator, OrdinaryBlock.right,
    OrdinaryBlock.inside, wedgePiece_eq_iSup_wedgeRight b W k]
  all_goals exact Submodule.map_id _

/-- Independent left and right rank witnesses for the four-type child systems
produce a single full parent tuple. Witness frames themselves may be singular.
The full-frame locus and the two rank loci are intersected in one polynomial ring. -/
theorem ordinary_split_of_child_ranks (b : Basis ι K H) (k : ℕ) (tag : I → OrdinaryBlock)
    (available : ∀ i, (tag i).length k ≤ Fintype.card ι) {l r : ℕ}
    (hL : ∃ f : ∀ i, Fin ((tag i).length k) → H,
      l ≤ finrank K ↥(⨆ i, OrdinaryBlock.left k (ordinaryFrameSpan (K := K) k tag f i)))
    (hR : ∃ f : ∀ i, Fin ((tag i).length k) → H,
      r ≤ finrank K ↥(⨆ i, (tag i).right k (ordinaryFrameSpan (K := K) k tag f i))) :
    ∃ f : ∀ i, Fin ((tag i).length k) → H, (∀ i, LinearIndependent K (f i)) ∧
      l+r ≤ finrank K ↥(⨆ i, (tag i).parent k (ordinaryFrameSpan (K := K) k tag f i)) := by
  let L := (b.exteriorPower (k+2)).equivFun
  let R := (b.exteriorPower (k+1)).equivFun
  let d := fun i => (tag i).length k
  have hls (W : I → Submodule K H) :
      (⨆ i, ⨆ j : ι, (powerPiece (W i) (k+1)).map
        (L.toLinearMap.comp (wedgeRight (k+1) (b j)))) =
      (⨆ i, OrdinaryBlock.left k (W i)).map L.toLinearMap := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    rw [OrdinaryBlock.left, wedgePiece_eq_iSup_wedgeRight b, Submodule.map_iSup]
    exact iSup_congr fun j => Submodule.map_comp _ _ _
  have hrs (W : I → Submodule K H) :
      (⨆ i, ⨆ j : rightColumns (tag i) ι, (powerPiece (W i) (rightDegree k (tag i))).map
        (R.toLinearMap.comp (rightGenerator b k (tag i) j))) =
      (⨆ i, (tag i).right k (W i)).map R.toLinearMap := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    rw [← iSup_rightGenerator b]
    rw [Submodule.map_iSup]
    exact iSup_congr fun j => Submodule.map_comp _ _ _
  have gl := generic_frame_sum_rank (d := d) b
    (p := fun _ => k+1) (c := fun _ => ι) (fun _ (j : ι) => L.toLinearMap.comp (wedgeRight (k+1) (b j))) (r := l) (by
      obtain ⟨f,hf⟩ := hL
      exact ⟨f, by rwa [hls, L.finrank_map_eq]⟩)
  have gr := generic_frame_sum_rank (d := d) b
    (p := fun i => rightDegree k (tag i)) (fun i j => R.toLinearMap.comp (rightGenerator b k (tag i) j)) (r := r) (by
      obtain ⟨f,hf⟩ := hR
      exact ⟨f, by rwa [hrs, R.finrank_map_eq]⟩)
  obtain ⟨x, hx, hl, hr⟩ := ((generic_commonFullFrames b available).and (gl.and gr)).exists
  rw [hls, L.finrank_map_eq] at hl
  rw [hrs, R.finrank_map_eq] at hr
  refine ⟨fun i => frameAt b (fun t => x ⟨i,t⟩), hx, ?_⟩
  rw [ordinary_split_span, ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq]
  rw [PureCone.finrank_trace, PureCone.leftTrace, PureCone.rightTrace,
    Submodule.prod_comap_inl, Submodule.prod_map_snd]
  exact Nat.add_le_add hl hr

/-- The signed-budget specialization of the ordinary common-frame rule.
The capacities and nominal budgets are the ones supplied by the caller's
ordinary split arithmetic. -/
theorem ordinary_split_signed (b : Basis ι K H) (k : ℕ) (tag : I → OrdinaryBlock)
    (available : ∀ i, (tag i).length k ≤ Fintype.card ι) {l r pL pR : ℕ}
    (budget : Compatible ((pL : ℤ)+pR-l-r) ((pL : ℤ)-l) ((pR : ℤ)-r))
    (hL : ∃ f : ∀ i, Fin ((tag i).length k) → H,
      min l pL ≤ finrank K ↥(⨆ i, OrdinaryBlock.left k (ordinaryFrameSpan (K := K) k tag f i)))
    (hR : ∃ f : ∀ i, Fin ((tag i).length k) → H,
      min r pR ≤ finrank K ↥(⨆ i, (tag i).right k (ordinaryFrameSpan (K := K) k tag f i))) :
    ∃ f : ∀ i, Fin ((tag i).length k) → H, (∀ i, LinearIndependent K (f i)) ∧
      min (l+r) (pL+pR) ≤ finrank K ↥(⨆ i, (tag i).parent k (ordinaryFrameSpan (K := K) k tag f i)) := by
  rw [← target_split budget]
  exact ordinary_split_of_child_ranks b k tag available hL hR

end Polynomial

end

end BDD.GeneralDegree
