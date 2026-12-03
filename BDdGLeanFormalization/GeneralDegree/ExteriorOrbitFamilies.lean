module

public import BDdGLeanFormalization.GeneralDegree.BlockOrbit
public import BDdGLeanFormalization.GeneralDegree.RightRectangular
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import BDdGLeanFormalization.PureConeFamilies
import BDdGLeanFormalization.ExteriorSquareInterpolation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Polynomial families of exterior subspace orbits -/

open Module exteriorPower Set Set.powersetCard MvPolynomial PolynomialRank
open PolynomialRank.Families ExteriorSquare
open scoped Classical

namespace BDD.GeneralDegree.ExteriorOrbit

@[expose] public section

variable {K H ι I : Type*} [Field K] [AddCommGroup H] [Module K H] [Fintype ι] [LinearOrder ι]

/-- Square coordinates of an endomorphism in basis `b`. -/
noncomputable def atMatrix (b : Basis ι K H) (x : ι × ι → K) : H →ₗ[K] H :=
  Matrix.toLin b b (Matrix.of fun i j => x (i,j))

/-- Conversely every endomorphism has its matrix parameters. -/
theorem atMatrix_coordinates (b : Basis ι K H) (g : H →ₗ[K] H) :
    atMatrix b (fun ij => LinearMap.toMatrix b b g ij.1 ij.2) = g := by
  simp only [atMatrix]
  rw [show (Matrix.of fun i j => LinearMap.toMatrix b b g i j) = LinearMap.toMatrix b b g
    from rfl, Matrix.toLin_toMatrix]

/-- The determinant of a square parameter matrix defines a generic
admissible set. -/
theorem generic_det : Generic (fun x : ι × ι → K =>
    (Matrix.of fun i j => x (i,j) : Matrix ι ι K).det ≠ 0) := by
  let M : Matrix ι ι (MvPolynomial (ι × ι) K) := Matrix.of fun i j => X (i,j)
  have he (x : ι × ι → K) : eval x M.det = (Matrix.of fun i j => x (i,j)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact eval_X _
  refine ⟨M.det, ?_, fun x hx => by rwa [he] at hx⟩
  have h := he (fun ij => (1 : Matrix ι ι K) ij.1 ij.2)
  rw [show (Matrix.of fun i j => (1 : Matrix ι ι K) i j) = 1 from rfl, Matrix.det_one] at h
  exact fun hz => by rw [hz, map_zero] at h; exact zero_ne_one h

/-- The change of basis defined by admissible square parameters. -/
noncomputable def atEquiv (b : Basis ι K H) (x : ι × ι → K)
    (hx : (Matrix.of fun i j => x (i,j) : Matrix ι ι K).det ≠ 0) : H ≃ₗ[K] H :=
  Matrix.toLinearEquiv b _ (isUnit_iff_ne_zero.mpr hx)

@[simp] theorem atEquiv_toLinearMap (b : Basis ι K H) (x : ι × ι → K) (hx) :
    (atEquiv b x hx).toLinearMap = atMatrix b x := rfl

theorem det_coordinates_ne_zero [FiniteDimensional K H] (b : Basis ι K H)
    (g : H ≃ₗ[K] H) : (LinearMap.toMatrix b b g.toLinearMap).det ≠ 0 := by
  rw [LinearMap.det_toMatrix, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]
  exact g.ker

/-- The matrix of minors, with rows and columns indexed by exterior basis
wedges. A single matrix acts on the entire input subspace. -/
noncomputable def minors (p : ℕ) :
    Matrix (powersetCard ι p) (powersetCard ι p) (MvPolynomial (ι × ι) K) :=
  Matrix.of fun s t =>
    (Matrix.of fun i j : Fin p => X (ofFinEmbEquiv.symm s j, ofFinEmbEquiv.symm t i)).det

theorem eval_minors (b : Basis ι K H) (p : ℕ) (x : ι × ι → K)
    (s t : powersetCard ι p) :
    eval x (minors (K := K) p s t) =
      (b.exteriorPower p).repr (exteriorPower.map p (atMatrix b x) (b.exteriorPower p t)) s := by
  rw [exteriorPower.basis_apply, ιMulti_family, map_apply_ιMulti, repr_ιMulti_eq_det]
  rw [minors, Matrix.of_apply, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_X,
    Function.comp_apply, Basis.coord_apply]
  rw [← LinearMap.toMatrix_apply, atMatrix, LinearMap.toMatrix_toLin]
  rfl

/-- Pad a basis of the template subspace with zeros to a common finite column type. -/
noncomputable def generator [FiniteDimensional K H] {p : ℕ} (Q : Submodule K (⋀[K]^p H))
    (j : Fin (Fintype.card (powersetCard ι p))) : ⋀[K]^p H :=
  letI : Module.Free K ↥Q := Module.Free.of_divisionRing K (↥Q)
  if hj : j.val < finrank K Q then
    (Module.finBasis K (↥Q) ⟨j.val, hj⟩ : Q).val else 0

private theorem span_generator [FiniteDimensional K H] (b : Basis ι K H) {p : ℕ}
    (Q : Submodule K (⋀[K]^p H)) :
    Submodule.span K (range (generator (ι := ι) Q)) = Q := by
  let _ : Module.Free K ↥Q := Module.Free.of_divisionRing K (↥Q)
  have hcard : finrank K Q ≤ Fintype.card (powersetCard ι p) := by
    rw [← finrank_eq_card_basis (b.exteriorPower p)]
    exact Submodule.finrank_le Q
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    unfold generator
    split
    · exact Subtype.property _
    · exact Submodule.zero_mem _
  · have hs : Submodule.span K (range (Q.subtype ∘ Module.finBasis K (↥Q))) = Q := by
      rw [range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top, Submodule.range_subtype]
    refine hs.ge.trans ?_
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    refine ⟨j.castLE hcard, ?_⟩
    simp [generator, j.isLt]

variable [FiniteDimensional K H]

/-- Polynomial columns for the images of the template generators. -/
noncomputable def polynomial (b : Basis ι K H) {p : ℕ} (Q : Submodule K (⋀[K]^p H)) :
    Matrix (powersetCard ι p) (Fin (Fintype.card (powersetCard ι p))) (MvPolynomial (ι × ι) K) :=
  Matrix.of fun s j => ∑ t : powersetCard ι p,
    minors p s t * C ((b.exteriorPower p).repr (generator (ι := ι) Q j) t)

theorem colSpace_polynomial (b : Basis ι K H) {p : ℕ} (Q : Submodule K (⋀[K]^p H))
    (x : ι × ι → K) :
    colSpace (polynomial b Q) x =
      (Q.map (exteriorPower.map p (atMatrix b x))).map (b.exteriorPower p).equivFun.toLinearMap := by
  let E := b.exteriorPower p
  let A := exteriorPower.map p (atMatrix b x)
  have hc : ((polynomial b Q).map (eval x)).col =
      E.equivFun ∘ A ∘ generator (ι := ι) Q := by
    funext j s
    let L := (E.coord s).comp A
    have hz := congrArg L (E.sum_repr (generator (ι := ι) Q j))
    change eval x ((polynomial b Q) s j) = L (generator (ι := ι) Q j)
    rw [← hz]
    simp only [polynomial, Matrix.of_apply, map_sum, map_mul, eval_C, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [eval_minors b p x s t]
    exact mul_comm _ _
  change Submodule.span K (range (((polynomial b Q).map (eval x)).col)) = _
  rw [hc]
  change Submodule.span K (range (E.equivFun.toLinearMap ∘ A ∘ generator (ι := ι) Q)) = _
  rw [range_comp, ← Submodule.map_span, range_comp, ← Submodule.map_span, span_generator b Q]

/-- The labelled orbit families in the common polynomial-rank interface. -/
noncomputable def families (b : Basis ι K H) {p : ℕ} (Q : I → Submodule K (⋀[K]^p H)) :
    Families K I (ι × ι) (powersetCard ι p) (Fin (Fintype.card (powersetCard ι p))) where
  matrix i := polynomial b (Q i)
  admissible _ := {x | (Matrix.of fun i j => x (i,j) : Matrix ι ι K).det ≠ 0}
  generic_admissible _ := generic_det
  dim i := finrank K (Q i)
  finrank_piece i x hx := by
    rw [colSpace_polynomial, LinearEquiv.finrank_map_eq,
      ← atEquiv_toLinearMap b x hx]
    exact (mapEquiv p (atEquiv b x hx)).finrank_map_eq (Q i)

/-- Exterior action conjugated into coordinates. -/
noncomputable def action (b : Basis ι K H) (p : ℕ) (g : H ≃ₗ[K] H) :=
  (b.exteriorPower p).equivFun.symm.trans ((mapEquiv p g).trans (b.exteriorPower p).equivFun)

theorem stable (b : Basis ι K H) {p : ℕ} (Q : I → Submodule K (⋀[K]^p H)) :
    (families b Q).StableImages (action b p) := by
  intro g i x hx
  let v := atEquiv b x hx
  let u := v.trans g.symm
  let y : ι × ι → K := fun ij => LinearMap.toMatrix b b u.toLinearMap ij.1 ij.2
  refine ⟨y, det_coordinates_ne_zero b u, ?_⟩
  change (colSpace (polynomial b (Q i)) x).map (action b p g).symm.toLinearMap =
    colSpace (polynomial b (Q i)) y
  let E := (b.exteriorPower p).equivFun
  have hg : (action b p g).symm.toLinearMap.comp E.toLinearMap =
      E.toLinearMap.comp (exteriorPower.map p g.symm.toLinearMap) := by
    apply LinearMap.ext
    intro z
    change E (exteriorPower.mapEquiv p g.symm (E.symm (E z))) = _
    rw [E.symm_apply_apply]
    rfl
  rw [colSpace_polynomial, colSpace_polynomial, ← Submodule.map_comp, hg,
    ← Submodule.map_comp, LinearMap.comp_assoc, ← exteriorPower.map_comp,
    Submodule.map_comp, atMatrix_coordinates]
  rfl

/-- Every label is detected at the full exterior dimension by irreducibility. -/
theorem detects [Infinite K] (b : Basis ι K H) {p : ℕ} (hp : p ≤ finrank K H)
    (Q : I → Submodule K (⋀[K]^p H)) (i : I) :
    (families b Q).Detects (action b p) i ((finrank K H).choose p) := by
  let E := (b.exteriorPower p).equivFun
  rw [← exteriorPower.finrank_eq (R := K) (M := H), E.finrank_eq]
  apply (families b Q).detects_of_irreducible
  intro A hA
  let S := A.comap E.toLinearMap
  have hS (g : H ≃ₗ[K] H) : S ≤ S.comap (exteriorPower.map p g.toLinearMap) := by
    intro x hx
    have he := hA g (show E x ∈ A from hx)
    change E (exteriorPower.mapEquiv p g (E.symm (E x))) ∈ A at he
    rw [E.symm_apply_apply] at he
    exact he
  have hm : S.map E.toLinearMap = A := Submodule.map_comap_eq_of_surjective E.surjective A
  rcases PureCone.exterior_irreducible hp S hS with he | he
  · left
    rw [← hm, he, Submodule.map_bot]
  · right
    rw [← hm, he, Submodule.map_top, LinearEquiv.range]

/-- The sum of independently moved exterior pieces. Each slot uses one
automorphism for its entire template. -/
noncomputable def orbitSum {S : Type*} {p : ℕ}
    (Q : S → Submodule K (⋀[K]^p H)) (g : S → H ≃ₗ[K] H) :
    Submodule K (⋀[K]^p H) :=
  ⨆ i, (Q i).map (exteriorPower.map p (g i).toLinearMap)

private theorem spanAt_atMatrix {S : Type*} (b : Basis ι K H) {p : ℕ}
    (Q : I → Submodule K (⋀[K]^p H)) (l : S → I) (x : S × ι × ι → K) :
    (families b Q).spanAt l x =
      (⨆ i, (Q (l i)).map (exteriorPower.map p (atMatrix b (fun j => x (i,j))))).map
        (b.exteriorPower p).equivFun.toLinearMap := by
  rw [Families.spanAt, Submodule.map_iSup]
  exact iSup_congr fun i => colSpace_polynomial b (Q (l i)) _

private theorem spanAt_orbit {S : Type*} (b : Basis ι K H) {p : ℕ}
    (Q : I → Submodule K (⋀[K]^p H)) (l : S → I) (x : S × ι × ι → K)
    (hx : (families b Q).ConfigAdmissible l x) :
    (families b Q).spanAt l x =
      (orbitSum (Q ∘ l) (fun i => atEquiv b (fun j => x (i,j)) (hx i))).map
        (b.exteriorPower p).equivFun.toLinearMap :=
  spanAt_atMatrix b Q l x

theorem exists_equiv_map_plane (U W : Submodule K H) (h : finrank K U = finrank K W) :
    ∃ g : H ≃ₗ[K] H, U.map g.toLinearMap = W := by
  let e := LinearEquiv.ofFinrankEq U W h
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hg ⟨u,hu⟩) ▸ (e ⟨u,hu⟩).property
  · intro w hw
    obtain ⟨u, hu⟩ := e.surjective ⟨w,hw⟩
    exact ⟨u.val, u.property, (hg u).symm.trans (congrArg Subtype.val hu)⟩

/-- Accepted labelled rectangular budgets give actual GL witnesses,
including the radial slots. Labels remain distinct through ties. -/
theorem exists_orbit_witnesses_of_rect [Infinite K] [Fintype I] [DecidableEq I]
    (b : Basis ι K H) {p : ℕ} (Q : I → Submodule K (⋀[K]^p H))
    (W : Submodule K H) (hW : finrank K W = p)
    (pieces : List (I × ℕ)) (radial : ℕ) (offset : ℤ)
    (checked : (RightSystem.mk ((finrank K H).choose p)
      (pieces.map fun (i,c) => (c,finrank K (Q i))) radial offset).rect = true) :
    ∃ (g : Slot (rightMultiplicity pieces) → H ≃ₗ[K] H) (gRad : Fin radial → H ≃ₗ[K] H),
      min ((finrank K H).choose p) ((pieces.map fun (i,c) => c*finrank K (Q i)).sum + radial) ≤
        finrank K ↥(orbitSum (Q ∘ Sigma.fst) g ⊔
          orbitSum (fun _ => powerPiece W p) gRad) := by
  let F := families b Q
  let l : Slot (rightMultiplicity pieces) → I := Sigma.fst
  have hp : p ≤ finrank K H := hW ▸ Submodule.finrank_le W
  have hl := right_nonradial_rank_of_rect F (action b p) (stable b Q) (detects b hp Q)
    pieces checked
  obtain ⟨x, hx, hr⟩ := ((F.generic_configAdmissible l).and (F.generic_configRank l)).exists
  let g (i : Slot (rightMultiplicity pieces)) := atEquiv b (fun j => x (i,j)) (hx i)
  let S := orbitSum (Q ∘ l) g
  rw [spanAt_orbit b Q l x hx, LinearEquiv.finrank_map_eq] at hr
  have hdim : finrank K (⋀[K]^p H) = (finrank K H).choose p := exteriorPower.finrank_eq ..
  let z := min radial (finrank K (⋀[K]^p H)-finrank K S)
  have hs := Submodule.finrank_le S
  have hcap : finrank K S + z ≤ finrank K (⋀[K]^p H) := by
    have hz := min_le_right radial (finrank K (⋀[K]^p H)-finrank K S)
    change z ≤ _ at hz
    omega
  obtain ⟨Z,hZ,hzr⟩ := exists_radial_extension (r := z) S hcap
  choose gZ hgZ using fun i => exists_equiv_map_plane W (Z i) (hW.trans (hZ i).symm)
  let gRad (i : Fin radial) := if hi : i.val < z then gZ ⟨i.val,hi⟩ else LinearEquiv.refl K H
  have he (i : Fin z) : gRad (i.castLE (min_le_left ..)) = gZ i := dite_eq_left i.isLt
  have hle : (S ⊔ ⨆ i, powerPiece (Z i) p) ≤
      S ⊔ orbitSum (fun _ : Fin radial => powerPiece W p) gRad := by
    apply sup_le_sup_left _ S
    apply iSup_le
    intro i
    have hi := le_iSup (fun j => (powerPiece W p).map
      (exteriorPower.map p (gRad j).toLinearMap)) (i.castLE (min_le_left ..))
    rwa [he, powerPiece_map_linear, hgZ] at hi
  have hn : (pieces.map fun (i,c) => c*finrank K (Q i)).sum ≤ finrank K S :=
    hl.trans_eq hr.symm
  refine ⟨g, gRad, ?_⟩
  have hneed : min ((finrank K H).choose p)
      ((pieces.map fun (i,c) => c*finrank K (Q i)).sum + radial) ≤ finrank K S + z := by
    rw [← hdim]
    change min (finrank K (⋀[K]^p H)) _ ≤
      finrank K S + min radial (finrank K (⋀[K]^p H)-finrank K S)
    rw [← Nat.add_min_add_left, Nat.add_sub_of_le hs, min_comm (finrank K S+radial)]
    exact min_le_min (le_rfl) (Nat.add_le_add_right hn radial)
  exact hneed.trans (hzr.symm.le.trans (Submodule.finrank_mono hle))

private theorem generic_rank_of_linear_maps {S : Type*} [Fintype S]
    (b : Basis ι K H) {p target : ℕ} (Q : S → Submodule K (⋀[K]^p H))
    (hw : ∃ f : S → H →ₗ[K] H,
      target ≤ finrank K ↥(⨆ i, (Q i).map (exteriorPower.map p (f i)))) :
    Generic (fun x : S × ι × ι → K => target ≤ finrank K ((families b Q).spanAt id x)) := by
  let F := families b Q
  obtain ⟨f, hf⟩ := hw
  let x : S × ι × ι → K := fun ij => LinearMap.toMatrix b b (f ij.1) ij.2.1 ij.2.2
  have he (i : S) : atMatrix b (fun j => x (i,j)) = f i := atMatrix_coordinates b (f i)
  have hr : target ≤ ((F.configMatrix id).map (eval x)).rank := by
    rw [← finrank_colSpace, Families.colSpace_configMatrix, spanAt_atMatrix,
      LinearEquiv.finrank_map_eq]
    simp only [id_eq]
    have eq : (⨆ i, (Q i).map (exteriorPower.map p (atMatrix b fun j => x (i,j)))) =
        ⨆ i, (Q i).map (exteriorPower.map p (f i)) := by
      exact iSup_congr fun i => congrArg (fun m => (Q i).map (exteriorPower.map p m)) (he i)
    exact eq.symm ▸ hf
  exact (generic_rank_ge _ hr).mono fun y hy => by
    rwa [← finrank_colSpace, Families.colSpace_configMatrix] at hy

/-- A rank witnessed by arbitrary endomorphisms is attained by automorphisms,
with a single map for every entire labelled exterior piece. -/
theorem exists_orbit_of_linear_maps [Infinite K] {S : Type*} [Fintype S]
    (b : Basis ι K H) {p target : ℕ} (Q : S → Submodule K (⋀[K]^p H))
    (hw : ∃ f : S → H →ₗ[K] H,
      target ≤ finrank K ↥(⨆ i, (Q i).map (exteriorPower.map p (f i)))) :
    ∃ g : S → H ≃ₗ[K] H, target ≤ finrank K ↥(orbitSum Q g) := by
  obtain ⟨x, hx, hr⟩ := (((families b Q).generic_configAdmissible id).and
    (generic_rank_of_linear_maps b Q hw)).exists
  rw [spanAt_orbit b Q id x hx, LinearEquiv.finrank_map_eq] at hr
  exact ⟨_, hr⟩

/-- Two orbit configurations on the same slots attain their respective
witnessed ranks at a common tuple of automorphisms. Both polynomial families
use the same square variables for each slot, even across exterior degrees. -/
theorem exists_simultaneous [Infinite K] {S : Type*} [Fintype S]
    (b : Basis ι K H) {p q l r : ℕ}
    (L : S → Submodule K (⋀[K]^p H)) (R : S → Submodule K (⋀[K]^q H))
    (hl : ∃ g, l ≤ finrank K ↥(orbitSum L g))
    (hr : ∃ g, r ≤ finrank K ↥(orbitSum R g)) :
    ∃ g, l ≤ finrank K ↥(orbitSum L g) ∧ r ≤ finrank K ↥(orbitSum R g) := by
  let A := families b L
  let B := families b R
  have hgen {d n : ℕ} (T : S → Submodule K (⋀[K]^d H))
      (ht : ∃ g, n ≤ finrank K ↥(orbitSum T g)) :=
    generic_rank_of_linear_maps b T (by obtain ⟨g,hg⟩ := ht; exact ⟨fun i => (g i).toLinearMap,hg⟩)
  obtain ⟨x, hx, hxl, hxr⟩ := ((A.generic_configAdmissible id).and
    ((hgen L hl).and (hgen R hr))).exists
  let g (i : S) := atEquiv b (fun j => x (i,j)) (hx i)
  have hx' : B.ConfigAdmissible id x := hx
  rw [spanAt_orbit b L id x hx, LinearEquiv.finrank_map_eq] at hxl
  rw [spanAt_orbit b R id x hx', LinearEquiv.finrank_map_eq] at hxr
  exact ⟨g, hxl, hxr⟩

/-- Signed trace gluing on genuine subspaces. The two child rank witnesses
lift to the same slot type, and each slot has one common parameter. -/
theorem exists_signed_parent_rank [Infinite K] {S : Type*} [Fintype S]
    (b : Basis ι K H) {p q l r pl pr : ℕ}
    (L : S → Submodule K (⋀[K]^p H)) (R : S → Submodule K (⋀[K]^q H))
    (P : (S → H ≃ₗ[K] H) → Submodule K ((⋀[K]^p H) × (⋀[K]^q H)))
    (hL : ∀ g, orbitSum L g ≤ PureCone.leftTrace (P g))
    (hR : ∀ g, orbitSum R g ≤ PureCone.rightTrace (P g))
    (hl : ∃ g, min l pl ≤ finrank K ↥(orbitSum L g))
    (hr : ∃ g, min r pr ≤ finrank K ↥(orbitSum R g))
    (hc : Compatible ((pl : ℤ)+pr-l-r) ((pl : ℤ)-l) ((pr : ℤ)-r)) :
    ∃ g, min (l+r) (pl+pr) ≤ finrank K (P g) := by
  obtain ⟨g, hl', hr'⟩ := exists_simultaneous b L R hl hr
  refine ⟨g, ?_⟩
  rw [← target_split hc, PureCone.finrank_trace]
  exact Nat.add_le_add (hl'.trans (Submodule.finrank_mono (hL g)))
    (hr'.trans (Submodule.finrank_mono (hR g)))

omit [Fintype ι] [LinearOrder ι] [FiniteDimensional K H] in
/-- Transport of orbit sums by the same ambient linear equivalence on the
templates and by conjugation on the slot automorphisms. -/
theorem orbitSum_map {V S : Type*} [AddCommGroup V] [Module K V] {p : ℕ}
    (e : H ≃ₗ[K] V) (Q : S → Submodule K (⋀[K]^p H)) (g : S → H ≃ₗ[K] H) :
    (orbitSum Q g).map (exteriorPower.map p e.toLinearMap) =
      orbitSum (fun i => (Q i).map (exteriorPower.map p e.toLinearMap))
        (fun i => (e.symm.trans (g i)).trans e) := by
  rw [orbitSum, orbitSum, Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [← Submodule.map_comp, ← Submodule.map_comp, ← exteriorPower.map_comp,
    ← exteriorPower.map_comp]
  congr 2
  apply LinearMap.ext
  intro x
  change e (g i x) = e (g i (e.symm (e x)))
  rw [e.symm_apply_apply]

end

end BDD.GeneralDegree.ExteriorOrbit
