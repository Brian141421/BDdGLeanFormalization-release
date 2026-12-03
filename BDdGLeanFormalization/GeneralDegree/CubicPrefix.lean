module

public import BDdGLeanFormalization.GeneralDegree.CommonFrames
public import BDdGLeanFormalization.GeneralDegree.Duality
import Mathlib.Algebra.CharZero.Infinite
public import BDdGLeanFormalization.GeneralDegree.MultigradedSupport
public import BDdGLeanFormalization.Trivector.FiniteClassification
import Mathlib.LinearAlgebra.DirectSum.Finite

/-! # Cubic tangent, cone and cofactor rank extension -/

open Module Set Set.powersetCard PolynomialRank MvPolynomial exteriorPower
open exteriorPower.Hyperplane
open scoped Classical DirectSum

namespace BDD.GeneralDegree

@[expose] public section

/-- The three variable cubic families. -/
inductive CubicPiece
  | tangent
  | cone
  | cofactor
  deriving DecidableEq

instance instFintypeCubicPiece : Fintype CubicPiece := ⟨{.tangent, .cone, .cofactor}, by
  intro i
  cases i <;> simp⟩

namespace CubicPiece

def size : CubicPiece → ℕ
  | .tangent => 3
  | .cone => 2
  | .cofactor => 4

def count (a c b : ℕ) : CubicPiece → ℕ
  | .tangent => a
  | .cone => c
  | .cofactor => b

def nominal (n : ℕ) : CubicPiece → ℕ
  | .tangent => 3*n-8
  | .cone => n-2
  | .cofactor => 4

variable {K V ι m : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def space (i : CubicPiece) (U : Submodule K V) : Submodule K (⋀[K]^3 V) :=
  match i with
  | .tangent | .cone => wedgePiece U 2
  | .cofactor => powerPiece U 3

theorem finrank_space [FiniteDimensional K V] (i : CubicPiece) (U : Submodule K V)
    (hu : finrank K U = i.size) (hn : 6 ≤ finrank K V) :
    finrank K (i.space U) = i.nominal (finrank K V) := by
  cases i
  · rw [space, finrank_tangent U (k := 2) hu]
    simp only [nominal]
    omega
  · exact finrank_cone U hu
  · exact finrank_cofactor U hu

theorem space_map_equiv {W : Type*} [AddCommGroup W] [Module K W]
    (i : CubicPiece) (U : Submodule K V) (g : V ≃ₗ[K] W) :
    (i.space U).map (exteriorPower.map 3 g.toLinearMap) = i.space (U.map g.toLinearMap) := by
  cases i
  · exact RankCertificate.map_wedgePiece_equiv g U 2
  · exact RankCertificate.map_wedgePiece_equiv g U 2
  · simp only [space, powerPiece_eq_range, ← LinearMap.range_comp, ← exteriorPower.map_comp]
    let e := U.equivMapOfInjective g.toLinearMap g.injective
    have he : g.toLinearMap.comp U.subtype = (U.map g.toLinearMap).subtype.comp e.toLinearMap := rfl
    rw [he, exteriorPower.map_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (exteriorPower.map_surjective (n := 3) e.surjective), Submodule.map_top]

variable [Fintype ι] [LinearOrder ι]

def rowOf (i : CubicPiece) (j : Fin i.size) : Fin 4 :=
  j.castLE (by cases i <;> decide)

private theorem rowOf_injective (i : CubicPiece) : Function.Injective (rowOf i) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)

noncomputable def frame (b : Basis ι K V) (i : CubicPiece) (x : Fin 4 × ι → K) :=
  frameAt b (fun t : Fin i.size × ι => x (rowOf i t.1,t.2))

omit [LinearOrder ι] in
private theorem frame_surjective (b : Basis ι K V) (i : CubicPiece) :
    Function.Surjective (i.frame b) := by
  intro v
  obtain ⟨x,rfl⟩ := frameAt_surjective b i.size v
  let e (t : Fin i.size × ι) : Fin 4 × ι := (rowOf i t.1,t.2)
  have he : Function.Injective e := fun _ _ h =>
    Prod.ext (rowOf_injective i (congrArg Prod.fst h)) (congrArg (Prod.snd : Fin 4 × ι → ι) h)
  obtain ⟨y, hy⟩ := he.surjective_comp_right (γ := K) x
  exact ⟨y, congrArg (frameAt b) hy⟩

universe u

def Columns (ι : Type u) : CubicPiece → Type u
  | .tangent => powersetCard (Fin 3) 2 × ι
  | .cone => powersetCard (Fin 2) 2 × ι
  | .cofactor => ULift.{u} (powersetCard (Fin 4) 3)

instance (i : CubicPiece) : Fintype (Columns ι i) := by
  cases i <;> unfold Columns <;> infer_instance

noncomputable def wedgeMatrix (b : Basis ι K V)
    (L : (⋀[K]^3 V) →ₗ[K] (m → K)) (s : ℕ) :
    Matrix m (powersetCard (Fin s) 2 × ι) (MvPolynomial (Fin s × ι) K) :=
  Matrix.of fun r t => exteriorFrameMatrix b (L.comp (wedgeRight 2 (b t.2))) s r t.1

private theorem colSpace_wedgeMatrix (b : Basis ι K V)
    (L : (⋀[K]^3 V) →ₗ[K] (m → K)) {s : ℕ} (x : Fin s × ι → K) :
    colSpace (wedgeMatrix b L s) x =
      (wedgePiece (Submodule.span K (range (frameAt b x))) 2).map L := by
  rw [wedgePiece_eq_iSup_wedgeRight b, Submodule.map_iSup]
  simp_rw [← Submodule.map_comp, powerPiece_eq_range, ← colSpace_exteriorFrameMatrix]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,j⟩,rfl⟩
    exact Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨p,rfl⟩)
  · refine iSup_le fun j => Submodule.span_le.mpr ?_
    rintro _ ⟨p,rfl⟩
    exact Submodule.subset_span ⟨(p,j),rfl⟩

noncomputable def rawMatrix (b : Basis ι K V) (L : (⋀[K]^3 V) →ₗ[K] (m → K))
    (i : CubicPiece) : Matrix m (Columns ι i) (MvPolynomial (Fin i.size × ι) K) :=
  match i with
  | .tangent => wedgeMatrix b L 3
  | .cone => wedgeMatrix b L 2
  | .cofactor => (exteriorFrameMatrix b L 4).submatrix id ULift.down

private theorem colSpace_rawMatrix (b : Basis ι K V) (L : (⋀[K]^3 V) →ₗ[K] (m → K))
    (i : CubicPiece) (x : Fin i.size × ι → K) :
    colSpace (rawMatrix b L i) x =
      (i.space (Submodule.span K (range (frameAt b x)))).map L := by
  cases i
  · exact colSpace_wedgeMatrix b L x
  · exact colSpace_wedgeMatrix b L x
  · rw [space, powerPiece_eq_range, ← colSpace_exteriorFrameMatrix b L x]
    unfold colSpace
    congr 1
    change Set.range (((exteriorFrameMatrix b L 4).map (eval x)).col ∘ ULift.down) = _
    rw [Set.range_comp, ULift.down_surjective.range_eq, Set.image_univ]
    rfl

/-- Polynomial columns for the cubic pieces, with zero columns at unused labels. -/
noncomputable def matrix (b : Basis ι K V) (L : (⋀[K]^3 V) →ₗ[K] (m → K))
    (i : CubicPiece) : Matrix m (Σ j, Columns ι j) (MvPolynomial (Fin 4 × ι) K) :=
  Matrix.of fun r t =>
    if h : t.1 = i then rename (fun u : Fin i.size × ι => (rowOf i u.1,u.2))
      (rawMatrix b L i r (h ▸ t.2)) else 0

theorem colSpace_matrix (b : Basis ι K V) (L : (⋀[K]^3 V) →ₗ[K] (m → K))
    (i : CubicPiece) (x : Fin 4 × ι → K) :
    colSpace (matrix b L i) x = (i.space (Submodule.span K (range (i.frame b x)))).map L := by
  rw [frame, ← colSpace_rawMatrix]
  have hcol (t : Columns ι i) :
      ((matrix b L i).map (eval x)).col ⟨i,t⟩ =
        ((rawMatrix b L i).map (eval (fun u => x (rowOf i u.1,u.2)))).col t := by
    funext r
    change eval x (matrix b L i r ⟨i,t⟩) = _
    simp [matrix, Matrix.col, eval_rename, Function.comp_def]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,t⟩,rfl⟩
    by_cases h : j = i
    · subst j
      rw [hcol]
      exact Submodule.subset_span ⟨t,rfl⟩
    · have hz : ((matrix b L i).map (eval x)).col ⟨j,t⟩ = 0 := by
        funext r
        change eval x (matrix b L i r ⟨j,t⟩) = _
        simp [matrix, h]
      rw [hz]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    rw [← hcol]
    exact Submodule.subset_span ⟨⟨i,t⟩,rfl⟩

omit [LinearOrder ι] in
theorem generic_frame [Infinite K] [FiniteDimensional K V]
    (b : Basis ι K V) (i : CubicPiece) (hn : 6 ≤ finrank K V) :
    Generic (fun x => LinearIndependent K (i.frame b x)) := by
  have hn' : i.size ≤ Fintype.card ι := by
    rw [← finrank_eq_card_basis b]
    cases i <;> simp only [size] <;> omega
  have h := generic_independent_projection b b LinearMap.id Function.surjective_id hn'
  exact (h.rename (fun t : Fin i.size × ι => (rowOf i t.1,t.2))
      (fun _ _ he => Prod.ext (rowOf_injective i (congrArg Prod.fst he))
        (congrArg (Prod.snd : Fin 4 × ι → ι) he))).mono (fun _ hy => hy)

/-- Maximal image dimension on full frames gives a constant-dimension family
also in quotient coordinates, including when an inactive label loses rank. -/
noncomputable def families [Infinite K] [FiniteDimensional K V] [Fintype m]
    (b : Basis ι K V) (L : (⋀[K]^3 V) →ₗ[K] (m → K))
    (hn : 6 ≤ finrank K V) :
    Families K CubicPiece (Fin 4 × ι) m (Σ j, Columns ι j) where
  matrix := matrix b L
  admissible i := {x | LinearIndependent K (i.frame b x) ∧
    finrank K (colSpace (matrix b L i) x) = maxRank (matrix b L i)}
  generic_admissible i := (generic_frame b i hn).and
    ((generic_maxRank (matrix b L i)).mono fun _ hx => (finrank_colSpace _ _).trans hx)
  dim i := maxRank (matrix b L i)
  finrank_piece _ _ hx := hx.2

theorem families_dim_le [Infinite K] [FiniteDimensional K V] [Fintype m]
    (b : Basis ι K V) (L : (⋀[K]^3 V) →ₗ[K] (m → K))
    (hn : 6 ≤ finrank K V) (i : CubicPiece) :
    (families b L hn).dim i ≤ i.nominal (finrank K V) := by
  obtain ⟨x,hx⟩ := ((families b L hn).generic_admissible i).exists
  rw [← (families b L hn).finrank_piece _ _ hx]
  change finrank K (colSpace (matrix b L i) x) ≤ _
  rw [colSpace_matrix]
  refine (Submodule.finrank_map_le _ _).trans_eq (finrank_space _ _ ?_ hn)
  exact finrank_span_eq_card hx.1 |>.trans (Fintype.card_fin _)

end CubicPiece

open CubicPiece (count nominal size)
open PolynomialRank.Families (Slot)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A tuple of full frames of each prescribed type, with a concrete lower bound
on its cubic exterior span together with an optional fixed background. -/
def CubicMixedRank (Q : Submodule K (⋀[K]^3 V)) (a c b R : ℕ) : Prop :=
  ∃ v : (s : Slot (count a c b)) → Fin s.1.size → V,
    (∀ s : Slot (count a c b), LinearIndependent K (v s)) ∧
    R ≤ finrank K ↥(Q ⊔ ⨆ s : Slot (count a c b), s.1.space (Submodule.span K (range (v s))))

theorem finrank_sup_iSup_le [FiniteDimensional K V] {I : Type*} [Fintype I]
    (Q : Submodule K V) (S : I → Submodule K V) :
    finrank K ↥(Q ⊔ ⨆ i, S i) ≤ finrank K Q + ∑ i, finrank K (S i) := by
  classical
  let f := DirectSum.coeLinearMap S
  have hf : finrank K ↥(⨆ i, S i) ≤ ∑ i, finrank K (S i) := by
    rw [← DirectSum.range_coeLinearMap, ← Module.finrank_directSum]
    exact LinearMap.finrank_range_le f
  have h := Submodule.finrank_sup_add_finrank_inf_eq Q (⨆ i, S i)
  omega

private theorem iSupIndep_of_finrank_sum [FiniteDimensional K V] {I : Type*} [Fintype I]
    (S : I → Submodule K V) (h : (∑ i, finrank K (S i)) ≤ finrank K ↥(⨆ i, S i)) :
    iSupIndep S := by
  classical
  let f := DirectSum.coeLinearMap S
  rw [← DirectSum.range_coeLinearMap, ← Module.finrank_directSum] at h
  change finrank K _ ≤ finrank K f.range at h
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact iSupIndep_of_dfinsupp_lsum_injective _ (LinearMap.ker_eq_bot.mp hker)

private lemma sum_kind_nominal (n a c b : ℕ) :
    (∑ s : Slot (count a c b), nominal n s.1) = a*(3*n-8)+c*(n-2)+4*b := by
  simp only [Fintype.sum_sigma, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have h : (Finset.univ : Finset CubicPiece) = {.tangent, .cone, .cofactor} := by
    ext i
    cases i <;> simp
  rw [h]
  simp [nominal, count]
  ring

/-- The nominal budget is also an upper bound for every full-frame witness. -/
theorem cubicMixed_finrank_le [FiniteDimensional K V] (Q : Submodule K (⋀[K]^3 V))
    (hn : 6 ≤ finrank K V) {a c b : ℕ}
    (v : (s : Slot (count a c b)) → Fin s.1.size → V)
    (hv : ∀ s, LinearIndependent K (v s)) :
    finrank K ↥(Q ⊔ ⨆ s : Slot (count a c b), s.1.space (Submodule.span K (range (v s)))) ≤
      finrank K Q + (a*(3*finrank K V-8)+c*(finrank K V-2)+4*b) := by
  refine (finrank_sup_iSup_le Q _).trans_eq ?_
  congr 1
  rw [← sum_kind_nominal]
  apply Finset.sum_congr rfl
  intro s _
  exact CubicPiece.finrank_space _ _ ((finrank_span_eq_card (hv s)).trans (Fintype.card_fin _)) hn

section Background

variable {B H : Type*} [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] [Infinite K]

/-- A proved full-frame cubic prefix can be extended by four-plane cofactors
in a proper stable background quotient. The dimension of the background
enters the prefix rank once; the correction uses only the variable pieces. -/
theorem cubic_fixed_background_extension
    (Q : Submodule K (⋀[K]^3 (B × H)))
    (hQ : InvariantSubmodule.Stable (pointwiseAction K B H 3) Q) (hQt : Q ≠ ⊤)
    (hn : 6 ≤ finrank K (B × H)) (hH : 4 ≤ finrank K H)
    {a c b R : ℕ} (prefixRank : CubicMixedRank Q a c 0 R)
    (cut : b = 0 ∨ R + (b-1)*4 + (3*finrank K (B × H)-8)*3 <
      (finrank K (B × H)).choose 3) :
    CubicMixedRank Q a c b (R+4*b) := by
  classical
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using prefixRank
  let bas := finBasis K (B × H)
  let coord := (finBasis K ((⋀[K]^3 (B × H)) ⧸ Q)).equivFun
  let L := coord.toLinearMap.comp Q.mkQ
  let F := CubicPiece.families bas L hn
  let ρ := quotientCoordinateAction Q hQ coord
  let d := count a c 0
  have hspan (e : CubicPiece → ℕ) (x : Slot e × _ → K) :
      F.spanAt (Sigma.fst : Slot e → CubicPiece) x =
        (⨆ s : Slot e, s.1.space (Submodule.span K (range
          (s.1.frame bas (fun j => x (s,j)))))).map L := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun s => CubicPiece.colSpace_matrix bas L s.1 _
  have hdim (S : Submodule K (⋀[K]^3 (B × H))) :
      finrank K ↥(Q ⊔ S) = finrank K Q + finrank K (S.map L) := by
    have he := RankCertificate.finrank_sup_eq_of_ker Q.mkQ S
    rw [Submodule.ker_mkQ] at he
    unfold L
    rwa [Submodule.map_comp, coord.finrank_map_eq]
  have hρ : F.StableImages ρ := by
    intro g i x hx
    obtain ⟨y, hy⟩ := CubicPiece.frame_surjective bas i (g.val.symm ∘ i.frame bas x)
    have hyfull : LinearIndependent K (i.frame bas y) := by
      rw [hy]
      exact hx.1.map' g.val.symm.toLinearMap g.val.symm.ker
    have hback : g.val ∘ i.frame bas y = i.frame bas x := by
      rw [hy]
      funext j
      exact g.val.apply_symm_apply _
    have hcomm : (ρ g).toLinearMap.comp L = L.comp (exteriorPower.map 3 g.val.toLinearMap) := by
      apply LinearMap.ext
      intro u
      exact quotientCoordinateAction_apply Q hQ coord g (Q.mkQ u)
    have hmap : (colSpace (F.matrix i) y).map (ρ g).toLinearMap =
        colSpace (F.matrix i) x := by
      change (colSpace (CubicPiece.matrix bas L i) y).map (ρ g).toLinearMap =
        colSpace (CubicPiece.matrix bas L i) x
      rw [CubicPiece.colSpace_matrix, CubicPiece.colSpace_matrix, ← Submodule.map_comp, hcomm,
        Submodule.map_comp, CubicPiece.space_map_equiv, Submodule.map_span, ← Set.range_comp]
      exact congrArg (fun f => (i.space (Submodule.span K (range f))).map L) hback
    refine ⟨y, ⟨hyfull, ?_⟩, (Submodule.map_symm_eq_iff (ρ g)).mpr hmap⟩
    exact ((ρ g).finrank_map_eq (colSpace (F.matrix i) y)).symm.trans
      ((congrArg (fun S : Submodule K (_ → K) => finrank K S) hmap).trans hx.2)
  obtain ⟨xₜ, hxₜ⟩ := (generic_transverse_cofactor_frames bas (q := 3) hH).exists
  obtain ⟨y,hy⟩ := CubicPiece.frame_surjective bas .cofactor (frameAt bas xₜ)
  let Z := Submodule.span K (range (frameAt bas xₜ))
  obtain ⟨hZd,hZ⟩ := frame_span_transverse (LinearMap.snd K B H) _ hxₜ
  have himage : colSpace (F.matrix .cofactor) y =
      ((LinearMap.range (exteriorPower.map 3 Z.subtype)).map Q.mkQ).map coord.toLinearMap := by
    change colSpace (CubicPiece.matrix bas L .cofactor) y = _
    rw [CubicPiece.colSpace_matrix, hy, CubicPiece.space, powerPiece_eq_range, Submodule.map_comp]
    rfl
  have hyad : y ∈ F.admissible .cofactor := by
    have hr : finrank K (colSpace (F.matrix .cofactor) y) = 4 := by
      rw [himage, coord.finrank_map_eq,
        (exterior_quotient_detector (Nat.le_of_succ_le hH) Z hZ Q hQ hQt).1,
        show finrank K Z = 4 from hZd]
      decide
    refine ⟨by rw [hy]; exact hxₜ.of_comp (LinearMap.snd K B H), ?_⟩
    change finrank K (colSpace (F.matrix .cofactor) y) = maxRank (F.matrix .cofactor)
    rw [hr]
    apply le_antisymm
    · have he := rank_le_maxRank (F.matrix .cofactor) y
      rw [← finrank_colSpace, hr] at he
      exact he
    · exact CubicPiece.families_dim_le bas L hn .cofactor
  have hprefix : R ≤ finrank K Q + F.rank d := by
    obtain ⟨v, _, hv⟩ := prefixRank
    choose x hx using fun s => CubicPiece.frame_surjective bas s.1 (v s)
    let z (t : Slot d × _) := x t.1 t.2
    have he := F.finrank_spanAt_le (Sigma.fst : Slot d → CubicPiece) z
    rw [hspan] at he
    change finrank K ((⨆ s : Slot d, s.1.space (Submodule.span K (range
      (s.1.frame bas (x s))))).map L) ≤ F.rank d at he
    have hxe : (⨆ s : Slot d, s.1.space (Submodule.span K (range
        (s.1.frame bas (x s))))) = (⨆ s : Slot d, s.1.space (Submodule.span K (range (v s)))) :=
      iSup_congr fun s => congrArg (fun w => s.1.space (Submodule.span K (range w))) (hx s)
    rw [hxe] at he
    rw [hdim] at hv
    exact hv.trans (Nat.add_le_add_left he _)
  have hr := fixed_background_cofactor_extension F Q hQ hQt coord hρ (Nat.le_of_succ_le hH)
    .cofactor Z hZ hZd y hyad himage d Set.univ (mem_univ _) (fun _ _ => mem_univ _)
    (P := 3*finrank K (B × H)-8)
    (fun i _ => (CubicPiece.families_dim_le bas L hn i).trans (by
      cases i <;> simp only [nominal] <;> omega)) hprefix (Nat.pos_of_ne_zero hb)
    (by rw [exteriorPower.finrank_eq]; exact cut.resolve_left hb)
  have hcounts : d + Pi.single CubicPiece.cofactor b = count a c b := by
    funext i
    cases i <;> simp [d, count]
  rw [hcounts] at hr
  let e := count a c b
  obtain ⟨x,hx,hrx⟩ :=
    ((F.generic_configAdmissible (Sigma.fst : Slot e → CubicPiece)).and
      (F.generic_configRank (Sigma.fst : Slot e → CubicPiece))).exists
  rw [hspan] at hrx
  refine ⟨fun s => s.1.frame bas (fun j => x (s,j)), fun s => (hx s).1, ?_⟩
  rw [hdim, hrx]
  change _ ≤ finrank K Q + F.rank (count a c b)
  simpa only [Nat.mul_comm b 4] using hr

end Background

section Ordinary

variable [Infinite K]

omit [Infinite K] in
/-- Transport an actual cubic configuration along an ambient equivalence. -/
theorem CubicMixedRank.map_equiv {W : Type*} [AddCommGroup W] [Module K W]
    {Q : Submodule K (⋀[K]^3 V)} {a c b R : ℕ}
    (h : CubicMixedRank Q a c b R) (e : V ≃ₗ[K] W) :
    CubicMixedRank (Q.map (exteriorPower.map 3 e.toLinearMap)) a c b R := by
  obtain ⟨v,hv,hr⟩ := h
  refine ⟨fun s => e ∘ v s, fun s => (hv s).map' e.toLinearMap e.ker, ?_⟩
  have he : (⨆ s : Slot (count a c b),
      s.1.space (Submodule.span K (range (e ∘ v s)))) =
      (⨆ s : Slot (count a c b), s.1.space (Submodule.span K (range (v s)))).map
        (exteriorPower.map 3 e.toLinearMap) := by
    rw [Submodule.map_iSup]
    apply iSup_congr
    intro s
    rw [CubicPiece.space_map_equiv s.1 _ e, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [he, ← Submodule.map_sup]
  have hi := exteriorPower.map_injective_field (n := 3) e.injective
  exact hr.trans_eq (Submodule.equivMapOfInjective _ hi _).finrank_eq

omit [Infinite K] in
/-- Taking two rows from each of the designated proxy planes gives the exact
ordinary tangent/cone prefix. -/
theorem cubic_prefix_of_independent_tangents [FiniteDimensional K V]
    {a c : ℕ} (hn : 6 ≤ finrank K V)
    (Q : Submodule K (⋀[K]^3 V))
    (v : Fin (a+c) → Fin 3 → V) (hv : ∀ j, LinearIndependent K (v j))
    (hi : iSupIndep (fun j => wedgePiece (Submodule.span K (range (v j))) 2))
    (hQ : Disjoint Q (⨆ j, wedgePiece (Submodule.span K (range (v j))) 2)) :
    CubicMixedRank Q a c 0 (finrank K Q + (a*(3*finrank K V-8)+c*(finrank K V-2))) := by
  let e : Slot (count a c 0) → Fin (a+c) :=
    fun ⟨i,j⟩ => match i with
    | .tangent => Fin.castAdd c j
    | .cone => Fin.natAdd a j
    | .cofactor => Fin.elim0 j
  have he : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    cases i <;> cases i'
    · change Fin.castAdd c j = Fin.castAdd c j' at h
      exact congrArg (Sigma.mk CubicPiece.tangent) (Fin.ext (congrArg (Fin.val : Fin (a+c) → ℕ) h))
    · have hh : j.val = a+j'.val := congrArg (Fin.val : Fin (a+c) → ℕ) h
      exact (Nat.not_lt_of_ge (by omega : a ≤ j.val) j.isLt).elim
    · exact Fin.elim0 j'
    · have hh : a+j.val = j'.val := congrArg (Fin.val : Fin (a+c) → ℕ) h
      exact (Nat.not_lt_of_ge (by omega : a ≤ j'.val) j'.isLt).elim
    · change Fin.natAdd a j = Fin.natAdd a j' at h
      exact congrArg (Sigma.mk CubicPiece.cone) (Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin (a+c) → ℕ) h)))
    · exact Fin.elim0 j'
    all_goals exact Fin.elim0 j
  have hsize (s : Slot (count a c 0)) : s.1.size ≤ 3 := by
    rcases s with ⟨i,j⟩
    cases i
    · change 3 ≤ 3; decide
    · change 2 ≤ 3; decide
    · exact Fin.elim0 j
  let w (s : Slot (count a c 0)) : Fin s.1.size → V :=
    fun j => v (e s) (j.castLE (hsize s))
  have hw (s : Slot (count a c 0)) : LinearIndependent K (w s) :=
    (hv (e s)).comp _ (Fin.castLE_injective _)
  let S (s : Slot (count a c 0)) := s.1.space (Submodule.span K (range (w s)))
  have hle (s : Slot (count a c 0)) :
      S s ≤ wedgePiece (Submodule.span K (range (v (e s)))) 2 := by
    have hle' : Submodule.span K (range (w s)) ≤ Submodule.span K (range (v (e s))) :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hmono : wedgePiece (Submodule.span K (range (w s))) 2 ≤
        wedgePiece (Submodule.span K (range (v (e s)))) 2 := by
      rw [wedgePiece_eq_iSup_wedgeRight (finBasis K V), wedgePiece_eq_iSup_wedgeRight (finBasis K V)]
      apply iSup_mono
      intro j
      apply Submodule.map_mono
      rw [powerPiece_eq_range, powerPiece_eq_range]
      rw [show (Submodule.span K (range (w s))).subtype =
        (Submodule.span K (range (v (e s)))).subtype.comp (Submodule.inclusion hle') from rfl,
        exteriorPower.map_comp]
      exact LinearMap.range_comp_le_range _ _
    rcases s with ⟨i,j⟩
    cases i
    · exact hmono
    · exact hmono
    · exact Fin.elim0 j
  have hS : iSupIndep S := (hi.comp he).mono hle
  have hd : Disjoint Q (⨆ s, S s) :=
    hQ.mono_right (iSup_le fun s => (hle s).trans (le_iSup (fun j => wedgePiece (Submodule.span K (range (v j))) 2) (e s)))
  have hsum : (∑ s, finrank K (S s)) = a*(3*finrank K V-8)+c*(finrank K V-2) := by
    simp_rw [show ∀ s, finrank K (S s) = nominal (finrank K V) s.1 from
      fun s => CubicPiece.finrank_space _ _ ((finrank_span_eq_card (hw s)).trans
        (Fintype.card_fin _)) hn]
    rw [sum_kind_nominal]
    simp
  refine ⟨w,hw,?_⟩
  change _ ≤ finrank K ↥(Q ⊔ ⨆ s, S s)
  have h := Submodule.finrank_sup_add_finrank_inf_eq Q (⨆ s, S s)
  rw [hd.eq_bot, finrank_bot, Nat.add_zero, finrank_iSup_of_indep S hS, hsum] at h
  exact h.ge

/-- A full proxy rank yields independence of all constituent tangent spaces. -/
theorem independent_tangents_of_cubic_rank {n t : ℕ} (hn : 6 ≤ n)
    (proxy : t*(3*n-8) ≤ Trivector.fullGenericRank K n t) :
    ∃ v : Fin t → Fin 3 → (Fin n → K),
      (∀ j, LinearIndependent K (v j)) ∧
      iSupIndep (fun j => wedgePiece (Submodule.span K (range (v j))) 2) := by
  obtain ⟨v,hv,hr⟩ := exists_full_maximum_frame (K := K) (p := 2) (n := n) (by omega) t
  refine ⟨v,hv,iSupIndep_of_finrank_sum _ ?_⟩
  rw [rank_frameMatrix, rank_degreeThree] at hr
  rw [← hr] at proxy
  have hd : finrank K (Fin n → K) = n := by simp
  have h (j : Fin t) : finrank K (wedgePiece (Submodule.span K (range (v j))) 2) = 3*n-8 := by
    have hvd : finrank K (Submodule.span K (range (v j))) = 3 :=
      (finrank_span_eq_card (hv j)).trans (Fintype.card_fin _)
    rw [finrank_tangent _ (k := 2) hvd, hd]
    omega
  simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact proxy

/-- Cubic extension from a pure proxy rank and the sharp stationarity cutoff. -/
theorem cubic_mixed_of_proxy {n a c b : ℕ} (hn : 6 ≤ n)
    (proxy : (a+c)*(3*n-8) ≤ Trivector.fullGenericRank K n (a+c))
    (cut : b = 0 ∨ a*(3*n-8)+c*(n-2)+(b-1)*4+(3*n-8)*3 < n.choose 3) :
    CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Fin n → K))) a c b
      (a*(3*n-8)+c*(n-2)+4*b) := by
  obtain ⟨v,hv,hi⟩ := independent_tangents_of_cubic_rank hn proxy
  have hd : finrank K (Fin n → K) = n := by simp
  have hp := cubic_prefix_of_independent_tangents (by rw [hd]; exact hn) ⊥ v hv hi disjoint_bot_left
  rw [finrank_bot, zero_add, hd] at hp
  let g : (Fin n → K) ≃ₗ[K] ((Fin 0 → K) × (Fin n → K)) := LinearEquiv.uniqueProd.symm
  have hdim : finrank K ((Fin 0 → K) × (Fin n → K)) = n := g.finrank_eq.symm.trans hd
  have hpr := hp.map_equiv g
  rw [Submodule.map_bot] at hpr
  have hQt : (⊥ : Submodule K (⋀[K]^3 ((Fin 0 → K) × (Fin n → K)))) ≠ ⊤ := by
    intro h
    have hh := exteriorPower.finrank_eq (R := K) (M := (Fin 0 → K) × (Fin n → K)) (n := 3)
    have hh' : finrank K (⋀[K]^3 ((Fin 0 → K) × (Fin n → K))) = 0 := by
      rw [← finrank_top, ← h, finrank_bot]
    rw [hh', hdim] at hh
    exact (Nat.choose_pos (by omega : 3 ≤ n)).ne' hh.symm
  have HH : 4 ≤ finrank K (Fin n → K) := by rw [hd]; omega
  have h := cubic_fixed_background_extension _ (fun _ => by simp) hQt (by rw [hdim]; exact hn) HH hpr
    (by simpa only [hdim] using cut)
  simpa only [Submodule.map_bot] using h.map_equiv g.symm

end Ordinary

/-- The existing finite inputs to the cubic classifier. -/
structure CubicFiniteInputs (K : Type*) [Field K] : Prop where
  rectangular : ∀ d, 4 ≤ d → d ≤ 5 → Trivector.Rect K d
  monitored : Trivector.B K 54
  oneBlock : ∀ n, 31 ≤ n → n ≤ 57 → ∀ e : Fin 2, Trivector.F K n e
  ordinary : ∀ n, 14 ≤ n → n ≤ 43 → Trivector.OrdinaryCheckpoints K n

theorem CubicFiniteInputs.classification [CharZero K] (h : CubicFiniteInputs K) :
    ∀ n r, 6 ≤ n → Trivector.fullGenericRank K n r = Trivector.expectedRank n r :=
  Trivector.classification_of_finite_ranks h.rectangular h.monitored h.oneBlock h.ordinary

/-- Concrete mixed rank from the cubic classifier at a nondefective proxy order. -/
theorem cubic_mixed_of_finite_inputs [CharZero K] (h : CubicFiniteInputs K)
    {n a c b : ℕ} (hn : 6 ≤ n)
    (proxy : (a+c)*(3*n-8) ≤ Trivector.expectedRank n (a+c))
    (cut : b = 0 ∨ a*(3*n-8)+c*(n-2)+(b-1)*4+(3*n-8)*3 < n.choose 3) :
    CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Fin n → K))) a c b
      (a*(3*n-8)+c*(n-2)+4*b) :=
  cubic_mixed_of_proxy hn ((h.classification n (a+c) hn).symm ▸ proxy) cut

set_option maxRecDepth 4096 in
/-- The archived left child attains its nominal cubic rank, with no direct
large matrix premise beyond the cubic classification's finite inputs. -/
theorem archived_253_left_from_cubic_finite [CharZero K] (h : CubicFiniteInputs K) :
    ∃ v : (s : Slot (count 2628 16 151503)) → Fin s.1.size → (Fin 250 → K),
      (∀ s, LinearIndependent K (v s)) ∧
      finrank K ↥(⨆ s : Slot (count 2628 16 151503),
        s.1.space (Submodule.span K (range (v s)))) = 2559956 := by
  have hr : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 (Fin 250 → K))) 2628 16 151503
      (2628*(3*250-8)+16*(250-2)+4*151503) :=
    cubic_mixed_of_finite_inputs h (by decide) (by decide) (by decide)
  obtain ⟨v,hv,hr⟩ := hr
  have hd : finrank K (Fin 250 → K) = 250 := by simp
  have hu := cubicMixed_finrank_le ⊥ (by rw [hd]; decide : 6 ≤ finrank K (Fin 250 → K)) v hv
  rw [hd, finrank_bot, zero_add, bot_sup_eq] at hu
  rw [bot_sup_eq] at hr
  exact ⟨v,hv,hu.antisymm hr⟩

end
end BDD.GeneralDegree
