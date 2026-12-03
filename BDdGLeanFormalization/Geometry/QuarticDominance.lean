module

public import BDdGLeanFormalization.Geometry.Dominance
public import BDdGLeanFormalization.GeneralDegree.QuarticException
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic

/-! # A dominant simultaneous parametrization of four four-planes -/

open Matrix MvPolynomial BDD.Geometry PolynomialRank Module

namespace BDD.GeneralDegree

@[expose] public section

attribute [local instance] Classical.decEq

private abbrev I := Fin 4
private abbrev B := Fin 2
private abbrev P := B × I
private abbrev Param := ((I × I × I) ⊕ ((P × P) ⊕ I))
private abbrev Out := I × I × Fin 8

private def label : P ≃ Fin 8 := finProdFinEquiv

private theorem label_val (b : B) (j : I) : (label (b,j)).val = b.val*4+j.val := by
  change j.val + 4*b.val = _
  omega

variable {K : Type*} [Field K]

private def paramRows {A : Type*} (x : Param → A) (p : I) : Matrix I I A :=
  Matrix.of fun i j => x (.inl (p,i,j))

private def paramAmbient {A : Type*} (x : Param → A) : Matrix P P A :=
  Matrix.of fun s t => x (.inr (.inl (s,t)))

private def paramDiag {A : Type*} (x : Param → A) (i : I) : A := x (.inr (.inr i))

/-- The two blocks of the untransformed frame. -/
private def rawBlocks {A : Type*} [CommRing A] (a : I → A) (p : I) (b : B) :
    Matrix I I A :=
  if p = 0 then if b = 0 then 1 else 0
  else if p = 1 then if b = 0 then 0 else 1
  else if b = 0 ∨ p = 2 then 1 else diagonal a

private def normalMatrix {A : Type*} [CommRing A] (a : I → A) (p : I) : Matrix I P A :=
  Matrix.of fun i s => rawBlocks a p s.1 i s.2

private theorem diagonal_eq_blocks (a : I → K) (p : I) (b : B) (i j : I) :
    quarticDiagonal a p i (label (b,j)) = rawBlocks a p b i j := by
  have hij : i.val < 4 := i.isLt
  have hj : j.val < 4 := j.isLt
  have hv : j.val = i.val ↔ i = j := by rw [Fin.ext_iff, eq_comm]
  have h01 : j.val + 4 ≠ i.val := by omega
  have h10 : j.val ≠ i.val + 4 := by omega
  unfold quarticDiagonal rawBlocks
  fin_cases p <;> fin_cases b <;>
    simp [label_val, Matrix.one_apply, Matrix.diagonal_apply, hv, h01, h10, Nat.add_comm]

private def acted {A : Type*} [CommRing A] (x : Param → A) (p : I) : Matrix I P A :=
  (paramRows x p * normalMatrix (paramDiag x) p) * paramAmbient x

private noncomputable def chart (K : Type*) [Field K] (o : Out) : MvPolynomial Param K :=
  acted (X (R := K)) o.1 o.2.1 (label.symm o.2.2)

private theorem normal_eval (x : Param → K) (p : I) :
    (normalMatrix (paramDiag X) p).map (eval x) = normalMatrix (paramDiag x) p := by
  ext i s
  obtain ⟨b,j⟩ := s
  simp only [normalMatrix, Matrix.map_apply, Matrix.of_apply]
  unfold rawBlocks
  fin_cases p <;> fin_cases b <;> by_cases hij : i=j <;>
    simp [Matrix.one_apply, hij, paramDiag]

private theorem eval_chart (x : Param → K) (p i : I) (k : Fin 8) :
    eval x (chart K (p,i,k)) =
      acted x p i (label.symm k) := by
  change ((acted X p).map (eval x)) i (label.symm k) = _
  unfold acted
  rw [Matrix.map_mul, Matrix.map_mul, normal_eval]
  have hr : (paramRows X p).map (eval x) = paramRows x p := by ext; simp [paramRows]
  have hg : (paramAmbient X).map (eval x) = paramAmbient x := by ext; simp [paramAmbient]
  rw [hr,hg]

private noncomputable def diff (x v : Param → K) (p : MvPolynomial Param K) : K :=
  ∑ i, eval x (pderiv i p)*v i

@[simp] private theorem diff_X (x v : Param → K) (i : Param) :
    diff x v (X i) = v i := by
  classical
  simp [diff, pderiv_X, Pi.single_apply, apply_ite]

@[simp] private theorem diff_zero (x v : Param → K) : diff x v 0 = 0 := by simp [diff]
@[simp] private theorem diff_one (x v : Param → K) : diff x v 1 = 0 := by simp [diff]

private theorem diff_add (x v : Param → K) (p q : MvPolynomial Param K) :
    diff x v (p+q) = diff x v p + diff x v q := by
  simp [diff, add_mul, Finset.sum_add_distrib]

private theorem diff_mul (x v : Param → K) (p q : MvPolynomial Param K) :
    diff x v (p*q) = diff x v p * eval x q + eval x p * diff x v q := by
  simp only [diff, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

private theorem diff_sum {T : Type*} [Fintype T] (x v : Param → K)
    (p : T → MvPolynomial Param K) : diff x v (∑ i, p i) = ∑ i, diff x v (p i) := by
  simp only [diff, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

private def origin (d : I → K) : Param → K :=
  Sum.elim (fun ⟨_,i,j⟩ => (1 : Matrix I I K) i j)
    (Sum.elim (fun ⟨s,t⟩ => (1 : Matrix P P K) s t) d)

private noncomputable def diffMatrix {m n : Type*} (x v : Param → K)
    (A : Matrix m n (MvPolynomial Param K)) : Matrix m n K :=
  A.map (diff x v)

private theorem diffMatrix_mul {m n o : Type*} [Fintype n] (x v : Param → K)
    (A : Matrix m n (MvPolynomial Param K)) (B' : Matrix n o (MvPolynomial Param K)) :
    diffMatrix x v (A*B') = diffMatrix x v A * B'.map (eval x) +
      A.map (eval x) * diffMatrix x v B' := by
  ext i j
  simp [diffMatrix, Matrix.mul_apply, diff_sum, diff_mul, Finset.sum_add_distrib]

private theorem normal_diff (d : I → K) (v : Param → K) (p : I) :
    diffMatrix (origin d) v (normalMatrix (paramDiag X) p) =
      Matrix.of (fun i (s : P) =>
        if p = 3 ∧ s.1 = 1 then diagonal (paramDiag v) i s.2 else 0) := by
  ext i s
  obtain ⟨b,j⟩ := s
  simp only [diffMatrix, normalMatrix, Matrix.map_apply, Matrix.of_apply]
  unfold rawBlocks
  fin_cases p <;> fin_cases b <;>
    by_cases hij : i=j <;> simp [Matrix.one_apply, hij, paramDiag]

set_option maxHeartbeats 1200000 in
/-- Differentiate the product of the row basis, the normal frame and the
ambient basis. Only the last block has an eigenvalue variation. -/
private theorem diff_chart (d : I → K) (v : Param → K) (p i : I) (b : B) (j : I) :
    diff (origin d) v (chart K (p,i,label (b,j))) =
      (paramRows v p * rawBlocks d p b) i j +
      (rawBlocks d p 0 * Matrix.of (fun m n => paramAmbient v (0,m) (b,n))) i j +
      (rawBlocks d p 1 * Matrix.of (fun m n => paramAmbient v (1,m) (b,n))) i j +
      (if p = 3 ∧ b = 1 then diagonal (paramDiag v) i j else 0) := by
  classical
  let x := origin d
  change diffMatrix x v (acted X p) i (label.symm (label (b,j))) = _
  unfold acted
  rw [label.symm_apply_apply, diffMatrix_mul, diffMatrix_mul, Matrix.map_mul]
  have hr : (paramRows X p).map (eval x) = (1 : Matrix I I K) := by
    ext; simp [paramRows,x,origin]
  have hg : (paramAmbient X).map (eval x) = (1 : Matrix P P K) := by
    ext; simp [paramAmbient,x,origin]
  have hrd : diffMatrix x v (paramRows X p) = paramRows v p := by
    ext; simp [paramRows,diffMatrix]
  have hgd : diffMatrix x v (paramAmbient X) = paramAmbient v := by
    ext; simp [paramAmbient,diffMatrix]
  have hd : paramDiag x = d := rfl
  rw [hr, hg, hrd, hgd, normal_eval, hd, normal_diff]
  simp only [Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.mul_apply, normalMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  abel

private theorem commutator_with_diagonal (d : I → K) (hd : Function.Injective d)
    (W : Matrix I I K) :
    let C : Matrix I I K := Matrix.of fun i j => if i=j then 0 else W i j/(d i-d j)
    diagonal d * C - C * diagonal d + diagonal (fun i => W i i) = W := by
  classical
  intro C
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : i=j
  · subst j
    simp [C]
  · have hne : d i-d j ≠ 0 := sub_ne_zero.mpr fun h => hij (hd h)
    simp [C, hij]
    field_simp

set_option maxHeartbeats 1800000 in
private theorem chart_differential_surjective (d : I → K) (hd : Function.Injective d) :
    Function.Surjective ((jacobian (chart K)).map (eval (origin d))).mulVec := by
  intro y
  let U (p : I) (b : B) : Matrix I I K := Matrix.of fun i j => y (p,i,label (b,j))
  let D : Matrix I I K := diagonal d
  let F := U 0 1
  let H := U 1 0
  let E := U 2 1 - U 2 0 + H - F
  let W := U 3 1 - F - D*E - (U 3 0-D*H)*D
  let C : Matrix I I K := Matrix.of fun i j => if i=j then 0 else W i j/(d i-d j)
  let delta (i : I) := W i i
  let block (s t : B) : Matrix I I K :=
    if s=0 then if t=0 then C else F else if t=0 then H else C+E
  let row (p : I) : Matrix I I K :=
    if p=0 then U 0 0-C else if p=1 then U 1 1-(C+E)
    else if p=2 then U 2 0-(C+H) else U 3 0-(C+D*H)
  let v : Param → K := Sum.elim (fun ⟨p,i,j⟩ => row p i j)
    (Sum.elim (fun ⟨s,t⟩ => block s.1 t.1 s.2 t.2) delta)
  refine ⟨v, ?_⟩
  funext ⟨p,i,k⟩
  let b := (label.symm k).1
  let j := (label.symm k).2
  have hk : k = label (b,j) := (label.apply_symm_apply k).symm
  rw [hk]
  change diff (origin d) v (chart K (p,i,label (b,j))) = U p b i j
  rw [diff_chart]
  have hr : paramRows v p = row p := rfl
  have hg (s t : B) : (Matrix.of (fun m n => paramAmbient v (s,m) (t,n))) = block s t := rfl
  have he : paramDiag v = delta := rfl
  rw [hr, hg, hg, he]
  have noncomm :
      (U 3 0-(C+D*H))*D+F+D*(C+E)+diagonal delta =
        (D*C-C*D+diagonal delta) + (F+D*E+(U 3 0-D*H)*D) := by
    noncomm_ring
  have hcomm : D*C-C*D+diagonal delta = W := commutator_with_diagonal d hd W
  have solve (p : I) (b : B) :
      row p * rawBlocks d p b + rawBlocks d p 0 * block 0 b + rawBlocks d p 1 * block 1 b +
        (if p = 3 ∧ b = 1 then diagonal delta else 0) = U p b := by
    fin_cases p <;> fin_cases b <;> unfold row block rawBlocks <;>
      norm_num [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul]
    case «3».«1» =>
      rw [show diagonal d = D from rfl, noncomm, hcomm]
      dsimp only [W]
      abel
    all_goals first | rfl | (rw [add_assoc, sub_add_cancel]) | (dsimp only [E]; abel)
  have result := congrArg (fun (A : Matrix I I K) => A i j) (solve p b)
  by_cases h : p = 3 ∧ b = 1
  · simpa only [ite_eq_left h, Matrix.add_apply] using result
  · simpa only [ite_eq_right h, Matrix.add_apply, Matrix.zero_apply] using result

private theorem vecMulLinear_mul {m n o : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (B' : Matrix n o K) :
    (A*B').vecMulLinear = B'.vecMulLinear.comp A.vecMulLinear := by
  apply LinearMap.ext
  intro x
  exact (Matrix.vecMul_vecMul x A B').symm

private theorem chart_rank_upper (x : Param → K) (hg : IsUnit (paramAmbient x))
    (hr : ∀ p, IsUnit (paramRows x p)) :
    (frameMatrix (fun p i j => eval x (chart K (p,i,j)))).rank ≤ 64 := by
  let e : (Fin 8 → K) ≃ₗ[K] (P → K) := LinearEquiv.funCongrLeft K K label
  let g := LinearEquiv.ofBijective (paramAmbient x).vecMulLinear
    ⟨Matrix.vecMul_injective_iff_isUnit.mpr hg, Matrix.vecMul_surjective_iff_isUnit.mpr hg⟩
  let G := e.trans (g.trans e.symm)
  let f := fun p i j => eval x (chart K (p,i,j))
  let v := quarticDiagonal (paramDiag x)
  have hv (p : I) : e.toLinearMap ∘ v p = (normalMatrix (paramDiag x) p).row := by
    funext i s
    obtain ⟨b,j⟩ := s
    exact diagonal_eq_blocks (paramDiag x) p b i j
  have hf (p : I) : e.toLinearMap ∘ f p = (acted x p).row := by
    funext i s
    change eval x (chart K (p,i,label s)) = acted x p i s
    rw [eval_chart, label.symm_apply_apply]
  have h (p : I) : (Submodule.span K (Set.range (v p))).map G.toLinearMap =
      Submodule.span K (Set.range (f p)) := by
    apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
    have hc : e.toLinearMap.comp G.toLinearMap = g.toLinearMap.comp e.toLinearMap := by
      exact LinearMap.ext fun z => e.apply_symm_apply (g (e z))
    rw [← Submodule.map_comp, hc, Submodule.map_comp,
      show (Submodule.span K (Set.range (v p))).map e.toLinearMap = _ by
        rw [Submodule.map_span, ← Set.range_comp, hv, ← range_vecMulLinear],
      show (Submodule.span K (Set.range (f p))).map e.toLinearMap = _ by
        rw [Submodule.map_span, ← Set.range_comp, hf, ← range_vecMulLinear]]
    unfold acted
    rw [vecMulLinear_mul, vecMulLinear_mul, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (Matrix.vecMul_surjective_iff_isUnit.mpr (hr p)))]
    rfl
  rw [← ambient_equiv_rank v f G h]
  exact quartic_diagonal_upper _

private theorem chart_admissible (K : Type*) [Field K] :
    Generic (fun x : Param → K =>
      IsUnit (paramAmbient x) ∧ ∀ p, IsUnit (paramRows x p)) := by
  have hm {T : Type} [Fintype T] [DecidableEq T]
      (A : Matrix T T (MvPolynomial Param K))
      (h : A.map (eval (origin (fun _ => (0 : K)))) = 1) :
      Generic (fun x : Param → K => IsUnit (A.map (eval x))) := by
    refine ⟨A.det, fun hz => ?_, fun x hx =>
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
        change ((eval x).mapMatrix A).det ≠ 0
        rwa [← RingHom.map_det]))⟩
    have he := (eval (origin (fun _ => (0 : K)))).map_det A
    have h1 : (eval (origin (fun _ => (0 : K)))).mapMatrix A = 1 := h
    rw [h1, Matrix.det_one, hz, map_zero] at he
    exact zero_ne_one he
  have hg (x : Param → K) : (paramAmbient X).map (eval x) = paramAmbient x := by
    ext; simp [paramAmbient]
  have hr (p : I) (x : Param → K) : (paramRows X p).map (eval x) = paramRows x p := by
    ext; simp [paramRows]
  exact ((hm (paramAmbient X) (hg _)).mono fun x hx => hg x ▸ hx).and
    (Generic.forall_fintype _ fun p =>
      (hm (paramRows X p) (hr p _)).mono fun x hx => hr p x ▸ hx)

/-- The rank of every four-frame configuration in exterior degree four is at
most 64. Density comes from a surjective evaluated polynomial Jacobian. -/
theorem quartic_four_frame_upper [CharZero K] (v : Fin 4 → Frame K (Fin 8) 3) :
    (frameMatrix v).rank ≤ 64 := by
  by_contra! h
  let d : I → K := fun i => (i.val : K)
  have hd : Function.Injective d := fun _ _ h => Fin.ext (Nat.cast_injective h)
  have hdom := algebraicIndependent_of_surjectiveJacobian (chart K) (origin d)
    (chart_differential_surjective d hd)
  let A := polynomialMatrix K 3 8 4
  let y : Out → K := fun z => v z.1 z.2.1 z.2.2
  have hy : 65 ≤ (A.map (eval y)).rank := by rwa [eval_polynomialMatrix]
  obtain ⟨q,hq,hqrank⟩ := generic_rank_ge A hy
  have hpull : bind₁ (chart K) q ≠ 0 := fun hz => hq (hdom (hz.trans (map_zero _).symm))
  obtain ⟨x, hx, hadm⟩ := ((show Generic (fun x : Param → K =>
      eval x (bind₁ (chart K) q) ≠ 0) from ⟨_, hpull, fun _ h => h⟩).and
      (chart_admissible K)).exists
  have he : eval (fun j => eval x (chart K j)) q ≠ 0 := by
    have heq : eval x (bind₁ (chart K) q) = eval (fun j => eval x (chart K j)) q :=
      eval₂Hom_bind₁ ..
    rwa [← heq]
  have hl : 65 ≤ ((polynomialMatrix K 3 8 4).map (eval fun j => eval x (chart K j))).rank :=
    hqrank _ he
  rw [eval_polynomialMatrix] at hl
  exact (Nat.not_succ_le_self 64) (hl.trans (chart_rank_upper x hadm.1 hadm.2))

/-- The outstanding exact exceptional rank, with no diagonalization premise. -/
theorem quartic_rank_four (K : Type*) [Field K] [CharZero K] :
    fullGenericRank K 3 8 4 = 64 :=
  le_antisymm (fullGenericRank_le_of_forall (K := K) quartic_four_frame_upper) (quartic_witness_4 K)

end

end BDD.GeneralDegree
