module

public import BDdGLeanFormalization.GeneralDegree.OrdinarySplit

/-! # Hyperplane peeling for cofactor pieces -/

open Module exteriorPower exteriorPower.Hyperplane Set PolynomialRank MvPolynomial
open scoped Classical

namespace BDD.GeneralDegree

@[expose] public section

variable {K H I ι : Type*} [Field K] [AddCommGroup H] [Module K H]

/-- The distinct choices of a generator frame in an ordinary peeling step. -/
inductive PeelBlock
  | tangent | cone | insideCofactor | outsideCofactor | commonLineTangent

/-- A frame size in the hyperplane for ambient exterior degree `k+1`. -/
def PeelBlock.length (k : ℕ) : PeelBlock → ℕ
  | .tangent | .outsideCofactor => k+1
  | .cone | .commonLineTangent => k
  | .insideCofactor => k+2

/-- Trace of a peeling block in the hyperplane. -/
noncomputable def PeelBlock.left (k : ℕ) (t : PeelBlock) (W : Submodule K H) :
    Submodule K (⋀[K]^(k+1) H) :=
  match t with
  | .tangent | .cone | .commonLineTangent => wedgePiece W k
  | .insideCofactor | .outsideCofactor => powerPiece W (k+1)

/-- Projected piece after removing the transverse coordinate. -/
noncomputable def PeelBlock.right (k : ℕ) (t : PeelBlock) (W : Submodule K H) :
    Submodule K (⋀[K]^k H) :=
  match t with
  | .insideCofactor => ⊥
  | .commonLineTangent => match k with
    | 0 => ⊥
    | j+1 => wedgePiece W j
  | _ => powerPiece W k

/-- The actual large-space wedge span of each specialized plane. -/
noncomputable def PeelBlock.parent (k : ℕ) (t : PeelBlock) (W : Submodule K H) :
    Submodule K (⋀[K]^(k+1) (H × K)) :=
  match t with
  | .tangent | .cone => wedgePiece (W.map (LinearMap.inl K H K)) k
  | .insideCofactor => powerPiece (W.map (LinearMap.inl K H K)) (k+1)
  | .outsideCofactor => powerPiece (outside W 0) (k+1)
  | .commonLineTangent => wedgePiece (outside W 0) k

theorem PeelBlock.parent_eq (k : ℕ) (hk : 0 < k) (t : PeelBlock) (W : Submodule K H) :
    t.parent k W = ((t.left k W).prod (t.right k W)).map (join k) := by
  cases t
  · exact ordinary_inside_template k W
  · exact ordinary_inside_template k W
  · change powerPiece (W.map (LinearMap.inl K H K)) (k+1) = _
    rw [powerPiece_inside, Submodule.map_inl]
    rfl
  · change powerPiece (outside W 0) (k+1) = _
    rw [powerPiece_outside, wedgeRight_zero]
    exact congrArg (Submodule.map (join k)) (graphSum_zero_eq_prod _ _)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact ordinary_outside_template j W

/-- The actual total span of all four peeling families is the direct product
of its calculated trace and right image. -/
theorem cofactor_peeling_span (k : ℕ) (hk : 0 < k) (tag : I → PeelBlock) (W : I → Submodule K H) :
    (⨆ i, (tag i).parent k (W i)) =
      ((⨆ i, (tag i).left k (W i)).prod (⨆ i, (tag i).right k (W i))).map (join k) := by
  simp_rw [PeelBlock.parent_eq k hk, ← Submodule.map_iSup]
  congr 1
  simp_rw [LinearMap.prod_eq_sup_map, Submodule.map_iSup]
  exact iSup_sup_eq

/-- Deterministic rank identity for every specialized cofactor peeling step. -/
theorem cofactor_peeling_rank [FiniteDimensional K H] (k : ℕ) (hk : 0 < k) (tag : I → PeelBlock)
    (W : I → Submodule K H) :
    finrank K ↥(⨆ i, (tag i).parent k (W i)) =
      finrank K ↥(⨆ i, (tag i).left k (W i)) +
      finrank K ↥(⨆ i, (tag i).right k (W i)) := by
  rw [cofactor_peeling_span k hk, ← (Submodule.equivMapOfInjective _ (join_injective _) _).finrank_eq,
    PureCone.finrank_trace, PureCone.leftTrace, PureCone.rightTrace,
    Submodule.prod_comap_inl, Submodule.prod_map_snd]

section Frames

variable [FiniteDimensional K H] [Infinite K] [Fintype ι] [LinearOrder ι] [Fintype I]

/-- Subspaces obtained from the concrete peeling frames. -/
noncomputable def peelFrameSpan (k : ℕ) (tag : I → PeelBlock)
    (f : ∀ i, Fin ((tag i).length k) → H) (i : I) : Submodule K H :=
  Submodule.span K (Set.range (f i))

private def PeelBlock.leftColumns (t : PeelBlock) (ι : Type*) : Type _ :=
  match t with
  | .tangent | .cone | .commonLineTangent => ι
  | .insideCofactor | .outsideCofactor => PUnit

private instance (t : PeelBlock) : Fintype (t.leftColumns ι) := by
  cases t <;> unfold PeelBlock.leftColumns <;> infer_instance

private def PeelBlock.leftDegree (k : ℕ) : PeelBlock → ℕ
  | .tangent | .cone | .commonLineTangent => k
  | .insideCofactor | .outsideCofactor => k+1

private noncomputable def PeelBlock.generatorL (b : Basis ι K H) (k : ℕ)
    (t : PeelBlock) : t.leftColumns ι → (⋀[K]^(t.leftDegree k) H) →ₗ[K] (⋀[K]^(k+1) H) :=
  match t with
  | .tangent | .cone | .commonLineTangent => fun j => wedgeRight k (b j)
  | .insideCofactor | .outsideCofactor => fun _ => LinearMap.id

private def PeelBlock.rightColumns (t : PeelBlock) (ι : Type*) : Type _ :=
  match t with
  | .commonLineTangent => ι
  | _ => PUnit

private instance (t : PeelBlock) : Fintype (t.rightColumns ι) := by
  cases t <;> unfold PeelBlock.rightColumns <;> infer_instance

private def PeelBlock.rightDegree (k : ℕ) : PeelBlock → ℕ
  | .commonLineTangent => k-1
  | _ => k

private noncomputable def PeelBlock.generatorR (b : Basis ι K H) (j : ℕ)
    (t : PeelBlock) : t.rightColumns ι → (⋀[K]^(t.rightDegree (j+1)) H) →ₗ[K] ⋀[K]^(j+1) H :=
  match t with
  | .commonLineTangent => fun l => wedgeRight j (b l)
  | .insideCofactor => fun _ => 0
  | .tangent | .cone | .outsideCofactor => fun _ => LinearMap.id

omit [FiniteDimensional K H] [Infinite K] [LinearOrder ι] in
private theorem PeelBlock.left_eq (b : Basis ι K H) (k : ℕ) (t : PeelBlock)
    (W : Submodule K H) :
    (⨆ j : t.leftColumns ι, (powerPiece W (t.leftDegree k)).map (t.generatorL b k j)) =
      t.left k W := by
  cases t <;> simp [PeelBlock.leftColumns, PeelBlock.leftDegree, PeelBlock.generatorL,
    PeelBlock.left, wedgePiece_eq_iSup_wedgeRight b]
  all_goals exact Submodule.map_id _

omit [FiniteDimensional K H] [Infinite K] [LinearOrder ι] in
private theorem PeelBlock.right_eq (b : Basis ι K H) (j : ℕ) (t : PeelBlock)
    (W : Submodule K H) :
    (⨆ u : t.rightColumns ι, (powerPiece W (t.rightDegree (j+1))).map (t.generatorR b j u)) =
      t.right (j+1) W := by
  cases t <;> simp [PeelBlock.rightColumns, PeelBlock.rightDegree, PeelBlock.generatorR,
    PeelBlock.right, wedgePiece_eq_iSup_wedgeRight b]
  all_goals first | exact Submodule.map_id _ | exact Submodule.map_zero _

omit [FiniteDimensional K H] in
/-- Separate ranks of the ordinary trace and projected systems are attained
simultaneously on full frames. An outside cofactor uses the same frame for
its left radial wedge and its right cofactor generators. -/
theorem generic_cofactor_peeling_of_child_ranks (b : Basis ι K H) (j : ℕ) (tag : I → PeelBlock)
    (available : ∀ i, (tag i).length (j+1) ≤ Fintype.card ι) {l r : ℕ}
    (hL : ∃ f : ∀ i, Fin ((tag i).length (j+1)) → H,
      l ≤ finrank K ↥(⨆ i, (tag i).left (j+1) (peelFrameSpan (K := K) (j+1) tag f i)))
    (hR : ∃ f : ∀ i, Fin ((tag i).length (j+1)) → H,
      r ≤ finrank K ↥(⨆ i, (tag i).right (j+1) (peelFrameSpan (K := K) (j+1) tag f i))) :
    Generic (fun x : (Σ i, Fin ((tag i).length (j+1)) × ι) → K =>
      let f := fun i => frameAt b (fun t => x ⟨i,t⟩)
      (∀ i, LinearIndependent K (f i)) ∧
      l ≤ finrank K ↥(⨆ i, (tag i).left (j+1) (peelFrameSpan (K := K) (j+1) tag f i)) ∧
      r ≤ finrank K ↥(⨆ i, (tag i).right (j+1) (peelFrameSpan (K := K) (j+1) tag f i))) := by
  let k := j+1
  let L := (b.exteriorPower (k+1)).equivFun
  let R := (b.exteriorPower k).equivFun
  let d := fun i => (tag i).length (j+1)
  have hl (W : I → Submodule K H) :
      (⨆ i, ⨆ j : (tag i).leftColumns ι,
        (powerPiece (W i) ((tag i).leftDegree k)).map
          (L.toLinearMap.comp ((tag i).generatorL b k j))) =
      (⨆ i, (tag i).left k (W i)).map L.toLinearMap := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    rw [← (tag i).left_eq b, Submodule.map_iSup]
    exact iSup_congr fun j => Submodule.map_comp _ _ _
  have hr (W : I → Submodule K H) :
      (⨆ i, ⨆ u : (tag i).rightColumns ι,
        (powerPiece (W i) ((tag i).rightDegree k)).map
          (R.toLinearMap.comp ((tag i).generatorR b j u))) =
      (⨆ i, (tag i).right k (W i)).map R.toLinearMap := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    rw [← (tag i).right_eq b j, Submodule.map_iSup]
    exact iSup_congr fun u => Submodule.map_comp _ _ _
  have gl := generic_frame_sum_rank (d := d) (p := fun i => (tag i).leftDegree k) b
    (fun i j => L.toLinearMap.comp ((tag i).generatorL b k j)) (r := l) (by
      obtain ⟨f,hf⟩ := hL
      exact ⟨f, by rwa [hl, L.finrank_map_eq]⟩)
  have gr := generic_frame_sum_rank (d := d) (p := fun i => (tag i).rightDegree k) b
    (fun i u => R.toLinearMap.comp ((tag i).generatorR b j u)) (r := r) (by
      obtain ⟨f,hf⟩ := hR
      exact ⟨f, by rwa [hr, R.finrank_map_eq]⟩)
  refine ((generic_commonFullFrames b available).and (gl.and gr)).mono ?_
  rintro x ⟨hf,hL',hR'⟩
  rw [hl,L.finrank_map_eq] at hL'
  rw [hr,R.finrank_map_eq] at hR'
  exact ⟨hf,hL',hR'⟩

/-- The same generic child bounds give an attainable parent rank. -/
theorem cofactor_peeling_of_child_ranks (b : Basis ι K H) (k : ℕ) (hk : 0 < k) (tag : I → PeelBlock)
    (available : ∀ i, (tag i).length k ≤ Fintype.card ι) {l r : ℕ}
    (hL : ∃ f : ∀ i, Fin ((tag i).length k) → H,
      l ≤ finrank K ↥(⨆ i, (tag i).left k (peelFrameSpan (K := K) k tag f i)))
    (hR : ∃ f : ∀ i, Fin ((tag i).length k) → H,
      r ≤ finrank K ↥(⨆ i, (tag i).right k (peelFrameSpan (K := K) k tag f i))) :
    ∃ f : ∀ i, Fin ((tag i).length k) → H, (∀ i, LinearIndependent K (f i)) ∧
      l+r ≤ finrank K ↥(⨆ i, (tag i).parent k (peelFrameSpan (K := K) k tag f i)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  obtain ⟨x,hf,hL',hR'⟩ := (generic_cofactor_peeling_of_child_ranks b j tag available hL hR).exists
  refine ⟨fun i => frameAt b (fun t => x ⟨i,t⟩),hf,?_⟩
  rw [cofactor_peeling_rank _ hk]
  exact Nat.add_le_add hL' hR'

/-- Signed budgets for the ordinary cofactor peel, using the same
offset compatibility as the historical internal steps. -/
theorem cofactor_peeling_signed (b : Basis ι K H) (k : ℕ) (hk : 0 < k) (tag : I → PeelBlock)
    (available : ∀ i, (tag i).length k ≤ Fintype.card ι) {l r pl pr : ℕ}
    (hc : Compatible ((pl : ℤ)+pr-l-r) ((pl : ℤ)-l) ((pr : ℤ)-r))
    (hL : ∃ f : ∀ i, Fin ((tag i).length k) → H,
      min l pl ≤ finrank K ↥(⨆ i, (tag i).left k (peelFrameSpan (K := K) k tag f i)))
    (hR : ∃ f : ∀ i, Fin ((tag i).length k) → H,
      min r pr ≤ finrank K ↥(⨆ i, (tag i).right k (peelFrameSpan (K := K) k tag f i))) :
    ∃ f : ∀ i, Fin ((tag i).length k) → H, (∀ i, LinearIndependent K (f i)) ∧
      min (l+r) (pl+pr) ≤ finrank K ↥(⨆ i, (tag i).parent k (peelFrameSpan (K := K) k tag f i)) := by
  rw [← target_split hc]
  exact cofactor_peeling_of_child_ranks b k hk tag available hL hR

end Frames

end

end BDD.GeneralDegree
