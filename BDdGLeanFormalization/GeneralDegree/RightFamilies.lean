module

public import BDdGLeanFormalization.GeneralDegree.RightRectangular
public import BDdGLeanFormalization.PureConeHyperplane
import Mathlib.Tactic.DeriveFintype

/-! # Concrete polynomial families for checked right subsystems -/

open Module Set Set.powersetCard PolynomialRank MvPolynomial exteriorPower exteriorPower.Hyperplane
open PolynomialRank.Families
open scoped Classical

namespace BDD.GeneralDegree

@[expose] public section

inductive RightKind
  | tangent | cofactor | cone | paired
  deriving DecidableEq

instance : Fintype RightKind :=
  ⟨{.tangent, .cofactor, .cone, .paired}, by intro x; cases x <;> simp⟩

namespace RightKind

def length (k : ℕ) : RightKind → ℕ
  | .tangent => k+1
  | .cofactor => k+2
  | .cone | .paired => k

def degree (k : ℕ) : RightKind → ℕ
  | .cofactor => k+1
  | _ => k

def rows (k : ℕ) (p : RightKind) (second : Bool) : Fin (p.length k) ↪ Fin (k+2) :=
  match p with
  | .tangent => Fin.castLEEmb (by simp [length])
  | .cofactor => Function.Embedding.refl _
  | .cone => Fin.castLEEmb (by simp [length])
  | .paired => match k with
    | 0 => Fin.castLEEmb (by decide)
    | a+1 => standardPairRows a second

variable {K H ι : Type*} [Field K] [AddCommGroup H] [Module K H] [Fintype ι]

noncomputable def generator (b : Basis ι K H) (k : ℕ) (p : RightKind) (j : ι) :
    (⋀[K]^(p.degree k) H) →ₗ[K] ⋀[K]^(k+1) H :=
  match p with
  | .cofactor => LinearMap.id
  | .tangent | .cone | .paired => wedgeRight k (b j)

/-- The frame may be padded with extra rows for the smaller right pieces. -/
noncomputable def piece (k : ℕ) (p : RightKind) (f : Fin (k+2) → H) :
    Submodule K (⋀[K]^(k+1) H) :=
  let W (s : Bool) := Submodule.span K (range (f ∘ p.rows k s))
  match p with
  | .tangent | .cone => wedgePiece (W false) k
  | .cofactor => powerPiece (W false) (k+1)
  | .paired => wedgePiece (W false) k ⊔ wedgePiece (W true) k

def dimension (k n : ℕ) : RightKind → ℕ
  | .tangent => (k+1)*(n-(k+1))+1
  | .cofactor => k+2
  | .cone => n-k
  | .paired => if k = 0 then n else 2*(n-k)-1

theorem piece_dimension [FiniteDimensional K H] (k : ℕ) (p : RightKind)
    (f : Fin (k+2) → H) (hf : LinearIndependent K f) (hn : k+2 ≤ finrank K H) :
    finrank K (p.piece (K := K) k f) = p.dimension k (finrank K H) := by
  have hd (s : Bool) : finrank K (Submodule.span K (range (f ∘ p.rows k s))) = p.length k :=
    (finrank_span_eq_card (hf.comp _ (p.rows k s).injective)).trans (Fintype.card_fin _)
  cases p with
  | tangent => exact (finrank_tangent _ (hd false)).trans (Nat.add_comm ..)
  | cofactor => exact finrank_cofactor _ (hd false)
  | cone => exact finrank_cone _ (hd false)
  | paired =>
    cases k with
    | zero =>
      have he : RightKind.paired.rows 0 true = RightKind.paired.rows 0 false := rfl
      change finrank K ↥(wedgePiece _ 0 ⊔
        wedgePiece (Submodule.span K (range (f ∘ RightKind.paired.rows 0 true))) 0) = finrank K H
      rw [he, sup_idem]
      simpa only [Nat.sub_zero] using finrank_cone _ (k := 0) (hd false)
    | succ a =>
      exact PureCone.auxPiece_dim f hf true hn

private abbrev ActiveColumns (k : ℕ) (ι : Type*) (p : RightKind) :=
  Bool × (powersetCard (Fin (p.length k)) (p.degree k) × ι)

private abbrev Columns (k : ℕ) (ι : Type*) := Σ p : RightKind, ActiveColumns k ι p

variable [LinearOrder ι] [Nonempty ι]

private noncomputable def activeMatrix (b : Basis ι K H) (k : ℕ) (p : RightKind) :
    Matrix (powersetCard ι (k+1)) (ActiveColumns k ι p) (MvPolynomial (Fin (k+2) × ι) K) :=
  let E := (b.exteriorPower (k+1)).equivFun
  fun i j =>
    rename (fun u : Fin (p.length k) × ι => (p.rows k j.1 u.1,u.2))
      (exteriorFrameMatrix b (E.toLinearMap.comp (p.generator b k j.2.2)) (p.length k) i j.2.1)

private noncomputable def polynomial (b : Basis ι K H) (k : ℕ) (p : RightKind) :
    Matrix (powersetCard ι (k+1)) (Columns k ι) (MvPolynomial (Fin (k+2) × ι) K) :=
  fun i j => if hp : j.1 = p then activeMatrix b k p i (hp ▸ j.2) else 0

private theorem polynomial_space (b : Basis ι K H) (k : ℕ) (p : RightKind)
    (x : Fin (k+2) × ι → K) :
    colSpace (polynomial b k p) x =
      (p.piece k (frameAt b x)).map (b.exteriorPower (k+1)).equivFun.toLinearMap := by
  let E := (b.exteriorPower (k+1)).equivFun
  let A := activeMatrix b k p
  have hpad : colSpace (polynomial b k p) x = colSpace A x := by
    unfold colSpace
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨j,u⟩,rfl⟩
      by_cases h : j = p
      · subst j
        refine Submodule.subset_span ⟨u,?_⟩
        funext i
        simp [A, polynomial, Matrix.col, Matrix.map_apply]
      · have he : ((polynomial b k p).map (eval x)).col ⟨j,u⟩ = 0 := by
          funext i
          simp [polynomial, Matrix.col, Matrix.map_apply, h]
        rw [he]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      refine Submodule.subset_span ⟨⟨p,j⟩,?_⟩
      funext i
      simp [A, polynomial, Matrix.col, Matrix.map_apply]
  let D (j : ι) := exteriorFrameMatrix b (E.toLinearMap.comp (p.generator b k j)) (p.length k)
  let y (s : Bool) (u : Fin (p.length k) × ι) := x (p.rows k s u.1,u.2)
  have hc (s : Bool) (t : powersetCard (Fin (p.length k)) (p.degree k)) (j : ι) :
      (A.map (eval x)).col (s,t,j) = ((D j).map (eval (y s))).col t :=
    funext fun i => eval_rename _ _ _
  have he : colSpace A x = ⨆ s : Bool, ⨆ j : ι, colSpace (D j) (y s) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨s,t,j⟩,rfl⟩
      rw [hc]
      exact Submodule.mem_iSup_of_mem s
        (Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨t,rfl⟩))
    · refine iSup_le fun s => iSup_le fun j => Submodule.span_le.mpr ?_
      rintro _ ⟨t,rfl⟩
      rw [← hc]
      exact Submodule.subset_span ⟨(s,t,j),rfl⟩
  let W (s : Bool) := Submodule.span K (range (frameAt b x ∘ p.rows k s))
  have hcol (s : Bool) (j : ι) :
      colSpace (D j) (y s) =
        ((powerPiece (W s) (p.degree k)).map (p.generator b k j)).map E.toLinearMap := by
    rw [colSpace_exteriorFrameMatrix, ← powerPiece_eq_range, Submodule.map_comp]
    rfl
  rw [hpad,he]
  simp only [hcol, ← Submodule.map_iSup]
  congr 1
  cases p
  · change (⨆ _ : Bool, ⨆ j : ι, (powerPiece (W false) k).map (wedgeRight k (b j))) = _
    rw [iSup_const, ← wedgePiece_eq_iSup_wedgeRight b]
    rfl
  · change (⨆ _ : Bool, ⨆ _ : ι, (powerPiece (W false) (k+1)).map LinearMap.id) = _
    simp [piece, W]
  · change (⨆ _ : Bool, ⨆ j : ι, (powerPiece (W false) k).map (wedgeRight k (b j))) = _
    rw [iSup_const, ← wedgePiece_eq_iSup_wedgeRight b]
    rfl
  · change (⨆ s : Bool, ⨆ j : ι, (powerPiece (W s) k).map (wedgeRight k (b j))) =
      wedgePiece (W false) k ⊔ wedgePiece (W true) k
    simp_rw [← wedgePiece_eq_iSup_wedgeRight b]
    rw [iSup_bool_eq, sup_comm]

theorem piece_map (k : ℕ) (p : RightKind) (f : Fin (k+2) → H) (g : H ≃ₗ[K] H) :
    (p.piece k f).map (exteriorPower.map (k+1) g.toLinearMap) = p.piece k (g ∘ f) := by
  have he (s : Bool) : (Submodule.span K (range (f ∘ p.rows k s))).map g.toLinearMap =
      Submodule.span K (range ((g ∘ f) ∘ p.rows k s)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  cases p <;> simp only [piece, Submodule.map_sup, RankCertificate.map_wedgePiece_equiv,
    ExteriorSquare.powerPiece_map_linear, he]

variable [FiniteDimensional K H] [Infinite K]

private noncomputable def families (b : Basis ι K H) (k : ℕ) (hk : k+2 ≤ finrank K H) :
    Families K RightKind (Fin (k+2) × ι) (powersetCard ι (k+1)) (Columns k ι) where
  matrix := polynomial b k
  admissible _ := {x | LinearIndependent K (frameAt b x)}
  generic_admissible _ :=
    (generic_independent_projection b b LinearMap.id Function.surjective_id
      (by rwa [← finrank_eq_card_basis b] : k+2 ≤ Fintype.card ι)).mono (fun _ hx => hx)
  dim p := p.dimension k (finrank K H)
  finrank_piece p x hx := by
    rw [polynomial_space, LinearEquiv.finrank_map_eq]
    exact piece_dimension k p _ hx hk

private noncomputable def action (b : Basis ι K H) (k : ℕ) (g : H ≃ₗ[K] H) :=
  (b.exteriorPower (k+1)).equivFun.symm.trans
    ((mapEquiv (k+1) g).trans (b.exteriorPower (k+1)).equivFun)

private theorem families_stable (b : Basis ι K H) (k : ℕ) (hk : k+2 ≤ finrank K H) :
    (families b k hk).StableImages (action b k) := by
  intro g p x hx
  obtain ⟨y,hy⟩ := frameAt_surjective b (k+2) (g.symm ∘ frameAt b x)
  have hy' : g ∘ frameAt b y = frameAt b x := by
    rw [hy]
    exact funext fun j => g.apply_symm_apply _
  let E := (b.exteriorPower (k+1)).equivFun
  let G := action b k g
  have hg : G.toLinearMap.comp E.toLinearMap =
      E.toLinearMap.comp (exteriorPower.map (k+1) g.toLinearMap) := by
    apply LinearMap.ext
    intro z
    change E (mapEquiv (k+1) g (E.symm (E z))) = _
    rw [E.symm_apply_apply]
    rfl
  refine ⟨y, ?_, (Submodule.map_symm_eq_iff G).mpr ?_⟩
  · change LinearIndependent K (frameAt b y)
    rw [hy]
    exact hx.map' g.symm.toLinearMap g.symm.ker
  · change (colSpace (polynomial b k p) y).map G.toLinearMap = colSpace (polynomial b k p) x
    rw [polynomial_space, polynomial_space, ← Submodule.map_comp, hg, Submodule.map_comp,
      piece_map, hy']

private theorem detects (b : Basis ι K H) (k : ℕ) (hk : k+2 ≤ finrank K H) (p : RightKind) :
    (families b k hk).Detects (action b k) p ((finrank K H).choose (k+1)) := by
  let E := (b.exteriorPower (k+1)).equivFun
  rw [← exteriorPower.finrank_eq (R := K) (M := H), E.finrank_eq]
  apply (families b k hk).detects_of_irreducible
  intro A hA
  let S := A.comap E.toLinearMap
  have hS (g : H ≃ₗ[K] H) : S ≤ S.comap (exteriorPower.map (k+1) g.toLinearMap) := by
    intro x hx
    have he := hA g (show E x ∈ A from hx)
    change E (mapEquiv (k+1) g (E.symm (E x))) ∈ A at he
    rw [E.symm_apply_apply] at he
    exact he
  have hm : S.map E.toLinearMap = A := Submodule.map_comap_eq_of_surjective E.surjective A
  rcases PureCone.exterior_irreducible (d := k+1) (by omega) S hS with he | he
  · left
    rw [← hm, he, Submodule.map_bot]
  · right
    rw [← hm, he, Submodule.map_top, LinearEquiv.range]

/-- The rectangular checker supplies full padded frames for every labelled
nonradial slot and full planes for the final radial slots. -/
theorem exists_right_frames_of_rect (b : Basis ι K H) (k : ℕ) (hk : k+2 ≤ finrank K H)
    (pieces : List (RightKind × ℕ)) (radial : ℕ) (offset : ℤ)
    (checked : (RightSystem.mk ((finrank K H).choose (k+1))
      (pieces.map fun (p,c) => (c,p.dimension k (finrank K H))) radial offset).rect = true) :
    ∃ (f : Slot (rightMultiplicity pieces) → Fin (k+2) → H) (U : Fin radial → Submodule K H),
      (∀ i, LinearIndependent K (f i)) ∧ (∀ i, finrank K (U i) = k+1) ∧
      min ((finrank K H).choose (k+1))
        ((pieces.map fun (p,c) => c*p.dimension k (finrank K H)).sum+radial) ≤
      finrank K ↥((⨆ i : Slot (rightMultiplicity pieces), i.1.piece k (f i)) ⊔ ⨆ i, powerPiece (U i) (k+1)) := by
  let F := families b k hk
  let d := rightMultiplicity pieces
  let l : Slot d → RightKind := Sigma.fst
  have hl := right_nonradial_rank_of_rect F (action b k) (families_stable b k hk)
    (detects b k hk) pieces checked
  obtain ⟨x,hx,hr⟩ := ((F.generic_configAdmissible l).and (F.generic_configRank l)).exists
  let f (i : Slot d) := frameAt b (fun j => x (i,j))
  let S := ⨆ i, (l i).piece (K := K) k (f i)
  let E := (b.exteriorPower (k+1)).equivFun
  have hS : F.spanAt l x = S.map E.toLinearMap := by
    unfold Families.spanAt S
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => polynomial_space b k (l i) _
  rw [hS, E.finrank_map_eq] at hr
  have hdim : finrank K (⋀[K]^(k+1) H) = (finrank K H).choose (k+1) := exteriorPower.finrank_eq ..
  let z := min radial (finrank K (⋀[K]^(k+1) H)-finrank K S)
  have hcap : finrank K S+z ≤ finrank K (⋀[K]^(k+1) H) := by
    have hsub := Submodule.finrank_le S
    dsimp [z]
    omega
  obtain ⟨Z,hZ,hzr⟩ := exists_radial_extension (r := z) S hcap
  let B := Module.finBasis K H
  have hb : k+1 ≤ finrank K H := by omega
  let W := Submodule.span K (range (B ∘ Fin.castLE hb))
  have hW : finrank K W = k+1 :=
    (finrank_span_eq_card (B.linearIndependent.comp _ (Fin.castLE_injective _))).trans (Fintype.card_fin _)
  let U (i : Fin radial) := if hi : i.val < z then Z ⟨i.val,hi⟩ else W
  have hz : z ≤ radial := min_le_left ..
  have he (i : Fin z) : U (i.castLE hz) = Z i := by
    exact dite_eq_left i.isLt
  have hle : (S ⊔ ⨆ i, powerPiece (Z i) (k+1)) ≤ S ⊔ ⨆ i, powerPiece (U i) (k+1) :=
    sup_le_sup_left (iSup_le fun i => (he i) ▸ (le_iSup (fun j => powerPiece (U j) (k+1)) (i.castLE hz))) _
  refine ⟨f,U,hx,fun i => ?_,?_⟩
  · by_cases hi : i.val < z
    · have he : U i = Z ⟨i.val,hi⟩ := dite_eq_left hi
      exact (congrArg (fun A : Submodule K H => finrank K A) he).trans (hZ _)
    · have he : U i = W := dite_eq_right hi
      exact (congrArg (fun A : Submodule K H => finrank K A) he).trans hW
  · have hn := hl.trans_eq hr.symm
    have hsub := Submodule.finrank_le S
    have hneed : min ((finrank K H).choose (k+1))
        ((pieces.map fun (p,c) => c*p.dimension k (finrank K H)).sum+radial) ≤ finrank K S+z := by
      change (pieces.map fun (p,c) => c*p.dimension k (finrank K H)).sum ≤ finrank K S at hn
      rw [← hdim]
      change min (finrank K (⋀[K]^(k+1) H)) _ ≤
        finrank K S + min radial (finrank K (⋀[K]^(k+1) H)-finrank K S)
      rw [← Nat.add_min_add_left, Nat.add_sub_of_le hsub, min_comm (finrank K S+radial)]
      exact min_le_min (le_rfl) (Nat.add_le_add_right hn radial)
    exact hneed.trans (hzr.symm.le.trans (Submodule.finrank_mono hle))

end RightKind
end
end BDD.GeneralDegree
