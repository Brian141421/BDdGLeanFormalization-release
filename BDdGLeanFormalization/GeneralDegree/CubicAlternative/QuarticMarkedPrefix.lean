module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FrozenOrbitExtension
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticOverlap
public import BDdGLeanFormalization.GeneralDegree.Multiway.Complement
public import BDdGLeanFormalization.GeneralDegree.Multiway.CommonPlacement
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.TangentReplayModel
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open ExteriorOrbit UnitTransfer SmallBlocks PolynomialRank.Families FixedRectangular

@[expose] public section

universe u

variable {K B H : Type u} [Field K] [Infinite K]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- Specialize cofactor extension to a prefix consisting solely of the
fixed background. The returned subspaces are exterior powers of actual planes. -/
theorem frozen_background_cofactors {p t : ℕ} (ht : 0 < t)
    (Q : Submodule K (⋀[K]^p (B × H)))
    (hs : InvariantSubmodule.Stable (pointwiseAction K B H p) Q) (hproper : Q ≠ ⊤)
    (hd : p + 1 ≤ finrank K H)
    (cut : finrank K Q + (t-1)*(p+1) + (p+1)*p < (finrank K (B × H)).choose p) :
    ∃ Z : Fin t → Submodule K (B × H), (∀ i, finrank K (Z i) = p+1) ∧
      finrank K Q + t*(p+1) ≤ finrank K ↥(Q ⊔ ⨆ i, powerPiece (Z i) p) := by
  obtain ⟨W,hw⟩ := plane_of_dimension (K := K) (H := H) (p+1) hd
  let f := LinearMap.inr K B H
  let U := W.map f
  have du : finrank K U = p+1 :=
    ((Submodule.equivMapOfInjective f LinearMap.inr_injective W).finrank_eq.symm).trans hw
  have hdis : Disjoint U (LinearMap.ker (LinearMap.snd K B H)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨w,_,rfl⟩ hwz
    have hz : w = 0 := hwz
    simp [hz]
  let T : Unit → Submodule K (⋀[K]^p (B × H)) := fun _ => powerPiece U p
  let d : Unit → ℕ := 0
  let g : Slot d → (B × H) ≃ₗ[K] (B × H) := fun _ => LinearEquiv.refl K _
  have dg : ∀ s z, g s (z,0) = (z,0) := fun _ _ => rfl
  have bound : ∀ i, i = () ∨ 0 < d i → finrank K ((T i).map Q.mkQ) ≤ p+1 := by
    intro i _
    exact (Submodule.finrank_map_le _ _).trans_eq (finrank_cofactor U du)
  have old : finrank K Q ≤ finrank K ↥(Q ⊔ orbitSum (T ∘ Sigma.fst) g) :=
    Submodule.finrank_mono le_sup_left
  obtain ⟨g',_,hr⟩ := frozen_cofactor_extension Q hs hproper T d () (by omega) U hdis du
    (powerPiece_eq_range U p) bound g dg old ht (by rwa [exteriorPower.finrank_eq])
  have ht' (i : Unit) : (d + (Pi.single () t : Unit → ℕ)) i = t := by cases i; simp [d]
  let ix (j : Fin t) : Slot (d + Pi.single () t) := ⟨(), j.cast (ht' ()).symm⟩
  let Z (j : Fin t) := U.map (g' (ix j)).toLinearMap
  refine ⟨Z, fun j => ((g' (ix j)).finrank_map_eq U).trans du, hr.trans ?_⟩
  apply Submodule.finrank_mono
  apply sup_le_sup_left
  apply iSup_le
  rintro ⟨⟨⟩,j⟩
  have hi : ix (j.cast (ht' ())) = ⟨(), j⟩ := by simp [ix]
  exact (powerPiece_map_linear _ U p).le.trans
    ((congrArg (fun s => powerPiece (U.map (g' s).toLinearMap) p) hi).ge.trans
      (le_iSup (fun j => powerPiece (Z j) p) (j.cast (ht' ()))))

/-- Append cofactor planes to a given tangent prefix, retaining the actual
background and the dimensions of each individual tangent plane. -/
theorem frozen_tangents_cofactors {p a t R P : ℕ} (ht : 0 < t)
    (Q : Submodule K (⋀[K]^(p+1) (B × H)))
    (hs : InvariantSubmodule.Stable (pointwiseAction K B H (p+1)) Q) (hproper : Q ≠ ⊤)
    (hd : p+2 ≤ finrank K H)
    (A : Fin a → Submodule K (B × H))
    (hP : ∀ i, finrank K (wedgePiece (A i) p) ≤ P) (hPc : p+2 ≤ P)
    (hr : R ≤ finrank K ↥(Q ⊔ ⨆ i, wedgePiece (A i) p))
    (cut : R + (t-1)*(p+2) + P*(p+1) < (finrank K (B × H)).choose (p+1)) :
    ∃ (A' : Fin a → Submodule K (B × H)) (Z : Fin t → Submodule K (B × H)),
      (∀ i, finrank K (A' i) = finrank K (A i)) ∧ (∀ i, finrank K (Z i) = p+2) ∧
      R + t*(p+2) ≤ finrank K ↥(Q ⊔ (⨆ i, wedgePiece (A' i) p) ⊔
        (⨆ i, powerPiece (Z i) (p+1))) := by
  obtain ⟨W,hw⟩ := plane_of_dimension (K := K) (H := H) (p+2) hd
  let f := LinearMap.inr K B H
  let U := W.map f
  have du : finrank K U = p+2 :=
    ((Submodule.equivMapOfInjective f LinearMap.inr_injective W).finrank_eq.symm).trans hw
  have hdis : Disjoint U (LinearMap.ker (LinearMap.snd K B H)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨w,_,rfl⟩ hwz
    have hz : w = 0 := hwz
    simp [hz]
  let I := Fin a ⊕ Unit
  let T : I → Submodule K (⋀[K]^(p+1) (B × H)) :=
    Sum.elim (fun i => wedgePiece (A i) p) (fun _ => powerPiece U (p+1))
  let d : I → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  let j : I := .inr ()
  let g : Slot d → (B × H) ≃ₗ[K] (B × H) := fun _ => LinearEquiv.refl K _
  have dg : ∀ s z, g s (z,0) = (z,0) := fun _ _ => rfl
  have bound : ∀ i, i = j ∨ 0 < d i → finrank K ((T i).map Q.mkQ) ≤ P := by
    rintro (i | _) _
    · exact (Submodule.finrank_map_le _ _).trans (hP i)
    · exact (Submodule.finrank_map_le _ _).trans ((finrank_cofactor U du).le.trans hPc)
  have old : R ≤ finrank K ↥(Q ⊔ orbitSum (T ∘ Sigma.fst) g) := hr.trans
    (Submodule.finrank_mono (sup_le_sup_left (iSup_le fun i => by
      have h := le_iSup (fun s : Slot d => (T s.1).map (exteriorPower.map (p+1)
        (g s).toLinearMap)) ⟨.inl i,⟨0, Nat.zero_lt_succ 0⟩⟩
      change (wedgePiece (A i) p).map (exteriorPower.map (p+1) LinearMap.id) ≤ _ at h
      rwa [exteriorPower.map_id, Submodule.map_id] at h) _))
  obtain ⟨g',_,rank⟩ := frozen_cofactor_extension Q hs hproper T d j (by omega) U hdis du
    (powerPiece_eq_range U (p+1)) bound g dg old ht (by rwa [exteriorPower.finrank_eq])
  let d' : I → ℕ := d + Pi.single j t
  have hleft (i : Fin a) : d' (.inl i) = 1 := by simp [d',d,j]
  have hright : d' (.inr ()) = t := by simp [d',d,j]
  let ia (i : Fin a) : Slot d' := ⟨.inl i,(0 : Fin 1).cast (hleft i).symm⟩
  let iz (i : Fin t) : Slot d' := ⟨.inr (),i.cast hright.symm⟩
  let A' (i : Fin a) := (A i).map (g' (ia i)).toLinearMap
  let Z (i : Fin t) := U.map (g' (iz i)).toLinearMap
  refine ⟨A', Z, fun i => (g' (ia i)).finrank_map_eq _, fun i =>
    ((g' (iz i)).finrank_map_eq U).trans du, rank.trans ?_⟩
  apply Submodule.finrank_mono
  rw [sup_assoc]
  apply sup_le_sup_left
  apply iSup_le
  rintro ⟨i | ⟨⟩,v⟩
  · have hi : ia i = ⟨.inl i,v⟩ := by
      have hv : v.val < d' (.inl i) := v.isLt
      rw [hleft] at hv
      refine Sigma.ext (show (ia i).1 = Sum.inl i from rfl) ?_
      apply heq_of_eq
      apply Fin.ext
      change 0 = v.val
      omega
    rw [← hi]
    exact (RankCertificate.map_wedgePiece_equiv _ _ _).le.trans
      ((le_iSup (fun i => wedgePiece (A' i) p) i).trans le_sup_left)
  · have hi : iz (v.cast hright) = ⟨.inr (),v⟩ := by simp [iz]
    rw [← hi]
    exact (powerPiece_map_linear _ U (p+1)).le.trans
      ((le_iSup (fun i => powerPiece (Z i) (p+1)) (v.cast hright)).trans le_sup_right)

omit [Infinite K] in
/-- Shrinking a finite family loses at most the sum of the individual
codimensions, even in the presence of a fixed background. -/
theorem finrank_sup_iSup_shrink {E I : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype I] (Q : Submodule K E)
    (A B : I → Submodule K E) (h : ∀ i, B i ≤ A i)
    (d : I → ℕ) (hd : ∀ i, finrank K (A i) ≤ finrank K (B i) + d i) :
    finrank K ↥(Q ⊔ ⨆ i, A i) ≤ finrank K ↥(Q ⊔ ⨆ i, B i) + ∑ i, d i := by
  classical
  have one (P : Submodule K E) (i : I) :
      finrank K ↥(P ⊔ A i) ≤ finrank K ↥(P ⊔ B i) + d i := by
    have eA := Submodule.finrank_sup_add_finrank_inf_eq P (A i)
    have eB := Submodule.finrank_sup_add_finrank_inf_eq P (B i)
    have infs := Submodule.finrank_mono (inf_le_inf_left P (h i))
    have step := hd i
    omega
  have aux (w : Finset I) : ∀ P : Submodule K E,
      finrank K ↥(P ⊔ ⨆ i ∈ w, A i) ≤
        finrank K ↥(P ⊔ ⨆ i ∈ w, B i) + ∑ i ∈ w, d i := by
    induction w using Finset.induction_on with
    | empty =>
      intro P
      have bot (F : I → Submodule K E) : (⨆ i ∈ (∅ : Finset I), F i) = ⊥ := by simp
      rw [bot, bot, Finset.sum_empty, add_zero]
    | insert i w hm ih =>
      intro P
      rw [Finset.iSup_insert, Finset.iSup_insert, Finset.sum_insert hm, ← sup_assoc, ← sup_assoc]
      have h' := ih (P ⊔ A i)
      have h'' := one (P ⊔ ⨆ j ∈ w, B j) i
      rw [sup_right_comm P (⨆ j ∈ w, B j) (A i),
        sup_right_comm P (⨆ j ∈ w, B j) (B i)] at h''
      omega
  have full (F : I → Submodule K E) : (⨆ i ∈ (Finset.univ : Finset I), F i) = ⨆ i, F i :=
    iSup_congr fun i => iSup_pos (Finset.mem_univ i)
  have he := aux Finset.univ Q
  rwa [full, full] at he

omit [Infinite K] in
/-- Convert selected quartic tangent slots into actual cones, retaining
the rank lower bound after subtracting their codimensions. -/
theorem quartic_shrink_cone_slots {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {a c R : ℕ} (Q : Submodule K (⋀[K]^4 V))
    (T : Fin (a+c) → Submodule K V) (dim : ∀ i, finrank K (T i) = 4)
    (rank : R+c*(1+4*(finrank K V-4)-(finrank K V-3)) ≤ finrank K ↥(Q ⊔ ⨆ i, wedgePiece (T i) 3)) :
    ∃ (A : Fin a → Submodule K V) (C : Fin c → Submodule K V),
      (∀ i, finrank K (A i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
      R ≤ finrank K ↥(Q ⊔ ((⨆ i, wedgePiece (A i) 3) ⊔ ⨆ i, wedgePiece (C i) 3)) := by
  let A (i : Fin a) := T (i.castAdd c)
  choose C' hC' using fun j : Fin c => plane_of_dimension (K := K) (H := ↥(T (j.natAdd a))) 3
    (by rw [dim]; decide)
  let C (j : Fin c) := (C' j).map (T (j.natAdd a)).subtype
  have hc (j : Fin c) : finrank K (C j) = 3 :=
    ((Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm).trans (hC' j)
  let W : Fin (a+c) → Submodule K V := Fin.addCases A C
  have le (i : Fin (a+c)) : W i ≤ T i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [W,A]
    · rw [show W (j.natAdd a) = C j from Fin.addCases_right ..]
      exact fun _ hx => (Submodule.mem_map.mp hx).elim fun y hy => hy.2 ▸ y.property
  let cost := 1+4*(finrank K V-4)-(finrank K V-3)
  let d : Fin (a+c) → ℕ := Fin.addCases (fun _ => 0) (fun _ => cost)
  have incl (i : Fin (a+c)) : wedgePiece (W i) 3 ≤ wedgePiece (T i) 3 := by
    apply Submodule.comap_mono
    rw [supportFiltration,supportFiltration]
    unfold embeddedPower
    gcongr
    exact le i
  have hd : ∀ i, finrank K (wedgePiece (T i) 3) ≤ finrank K (wedgePiece (W i) 3)+d i := by
    apply Fin.addCases
    · intro i
      rw [show W (i.castAdd c) = A i from Fin.addCases_left ..,
        show d (i.castAdd c) = 0 from Fin.addCases_left .., add_zero]
    · intro i
      rw [show W (i.natAdd a) = C i from Fin.addCases_right ..,
        show d (i.natAdd a) = cost from Fin.addCases_right ..,
        finrank_tangent _ (dim _), finrank_cone _ (hc i)]
      dsimp [cost]
      omega
  have step := finrank_sup_iSup_shrink Q (fun i => wedgePiece (T i) 3)
    (fun i => wedgePiece (W i) 3) incl d hd
  rw [PureCone.iSup_partition (fun i => wedgePiece (W i) 3), Fin.sum_univ_add] at step
  have eqA : (⨆ i : Fin a, wedgePiece (W (i.castAdd c)) 3) =
      ⨆ i, wedgePiece (A i) 3 := iSup_congr fun i => congrArg (fun U => wedgePiece U 3)
        (Fin.addCases_left ..)
  have eqC : (⨆ i : Fin c, wedgePiece (W (i.natAdd a)) 3) =
      ⨆ i, wedgePiece (C i) 3 := iSup_congr fun i => congrArg (fun U => wedgePiece U 3)
        (Fin.addCases_right ..)
  rw [eqA, eqC] at step
  simp only [d, Fin.addCases_left, Fin.addCases_right, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_zero, zero_add] at step
  have hstep : finrank K ↥(Q ⊔ ⨆ i, wedgePiece (T i) 3) ≤
      finrank K ↥(Q ⊔ ((⨆ i, wedgePiece (A i) 3) ⊔ ⨆ i, wedgePiece (C i) 3)) +
        c*cost := by
    exact step
  change R+c*cost ≤ _ at rank
  exact ⟨A,C,fun i => dim _,hc,by omega⟩

open Multiway

/-- All three layers of the common-two-line quartic prefix are realized
by one set of four-plane proxies. -/
theorem quartic_marked_prefix {s m t r : ℕ} (hs : 1 ≤ s) (hm : 4 ≤ m) (ht : 0 < t)
    (cut : s*(s*2-2+m) + (t-1)*4 + 12 < (s*2+m).choose 3)
    (hq : ∃ T : Fin t → Submodule K ((Ax s → K) × (Fin m → K)),
      (∀ i, finrank K (T i) = 4) ∧ r ≤ finrank K ↥(⨆ i, wedgePiece (T i) 3)) :
    let V := (Ax s → K) × (Fin m → K)
    let X := ((forwardTuple K hs).withComplement m).planes
    ∃ T : Fin t → Submodule K V, (∀ i, finrank K (T i) = 4) ∧
      r + 2*(s*(s*2-2+m)+4*t) + (s*(2*(s*2-2+m)+1)-loss s) ≤
        finrank K ↥((⨆ i, wedgePiece (outside (outside (X i) 0) 0) 3) ⊔
          ⨆ j, wedgePiece (((T j).map (LinearMap.inl K V K)).map
            (LinearMap.inl K (V × K) K)) 3) := by
  let V := (Ax s → K) × (Fin m → K)
  let S := (forwardTuple K hs).withComplement m
  let X := S.planes
  let C := ⨆ i, wedgePiece (X i) 2
  have hc : finrank K C = s*(s*2-2+m) := S.cone
  have hx (i : Fin s) : finrank K (X i) = 2 := S.plane_dim i
  have hD : finrank K ↥(⨆ i, wedgePiece (X i) 1) =
      s*(2*(s*2-2+m)+1)-loss s := Nat.eq_sub_of_add_eq S.tangent
  let f (i : Fin s) : Fin 3 → Ax s → K :=
    Fin.snoc (fun j => Pi.basisFun K (Ax s) (pairAxis i j)) 0
  have hframe (i : Fin s) :
      Submodule.span K (Set.range fun j => (f i j, (0 : Fin m → K))) = X i := by
    rw [show X i = _ from (forwardTuple K hs).withComplement_planes m i]
    change Submodule.span K (Set.range ((LinearMap.inl K (Ax s → K) (Fin m → K)) ∘ f i)) =
      (forwardPlanes K i).map _
    rw [Set.range_comp, ← Submodule.map_span]
    dsimp only [f]
    rw [Fin.range_snoc,
      Submodule.span_insert_zero, forwardPlanes, coordinateSpan]
    congr 1
    rw [pairAxes, Finset.coe_map, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  have room : 3 ≤ finrank K (Fin m → K) := by rw [finrank_coord]; omega
  have hbg := frozen_tangent_background (K := K) (H := Fin m → K) (by decide : 0 < 2) room f
  simp only [hframe] at hbg
  have extcut : finrank K C + (t-1)*(3+1)+(3+1)*3 < (finrank K V).choose 3 := by
    rw [hc, Module.finrank_prod, finrank_coord, finrank_coord]
    exact cut
  obtain ⟨P,hP,hC⟩ := frozen_background_cofactors ht C hbg.1 hbg.2
    (by simpa only [finrank_coord] using hm) extcut
  have hcubic : ∃ T : Fin t → Submodule K V, (∀ i, finrank K (T i) = 4) ∧
      s*(s*2-2+m)+4*t ≤ finrank K ↥(C ⊔ ⨆ i, powerPiece (T i) 3) := by
    refine ⟨P,hP,?_⟩
    rwa [hc, Nat.mul_comm t 4] at hC
  have dimV : 4 ≤ finrank K V := by
    rw [Module.finrank_prod, finrank_coord, finrank_coord]
    omega
  obtain ⟨T,dimT,hL,hR⟩ := quartic_cubic_proxy_simultaneous dimV C hq hcubic
  refine ⟨T,dimT,?_⟩
  rw [quartic_two_common_lines_rank X (fun i => (hx i).le) T, hD]
  exact Nat.add_le_add_right (Nat.add_le_add hL (Nat.mul_le_mul_left 2 hR)) _

/-- Use a checked quartic predecessor in the product coordinates required
by the two-common-line construction. -/
theorem quartic_product_prefix_of_achieves {s m t h r : ℕ}
    (room : 4+h ≤ s*2+m) (count : t ≤ r)
    (independent : r*tangentSize 4 h ≤ capacity 4 h)
    (predecessor : AchievesRoot K ⟨4,h,r⟩) :
    ∃ T : Fin t → Submodule K ((Ax s → K) × (Fin m → K)),
      (∀ i, finrank K (T i) = 4) ∧
        t*(1+4*(s*2+m-4)) ≤ finrank K ↥(⨆ i, wedgePiece (T i) 3) := by
  let V := (Ax s → K) × (Fin m → K)
  have size : finrank K V = s*2+m := by rw [Module.finrank_prod, finrank_coord, finrank_coord]
  have hq : ∃ T : Fin t → Submodule K V, (∀ i, finrank K (T i) = 4) ∧
      t*(1+4*(s*2+m-4)) ≤ finrank K ↥(⨆ i, wedgePiece (T i) 3) := by
    obtain ⟨T,hd,hi⟩ := quartic_prefix_of_achieves (n := s*2+m) (count := t)
      room count independent predecessor
    let e : (Fin (s*2+m) → K) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_coord, size])
    let U (i : Fin t) := (T i).map e.toLinearMap
    have hu (i : Fin t) : finrank K (U i) = 4 := (e.finrank_map_eq _).trans (hd i)
    refine ⟨U,hu,?_⟩
    have hi' := LinearMap.iSupIndep_map (extEquiv 4 e).toLinearMap (extEquiv 4 e).injective hi
    have he (i : Fin t) : (wedgePiece (T i) 3).map (extEquiv 4 e).toLinearMap =
        wedgePiece (U i) 3 := RankCertificate.map_wedgePiece_equiv _ _ _
    simp only [he] at hi'
    rw [finrank_iSup_of_indep _ hi']
    simp only [fun i => finrank_tangent (U i) (hu i), size, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  exact hq

/-- The independent quartic predecessor supplies the shared noncofactor
prefix for the historical complementary R0 at key `(5,46,10169)`. -/
theorem quartic_marked_prefix_5_46_10169 (K : Type u) [Field K] [Infinite K]
    (predecessor : AchievesRoot K ⟨4,43,1031⟩) :
    let V := (Ax 3 → K) × (Fin 41 → K)
    let X := ((forwardTuple K (s := 3) (by decide)).withComplement 41).planes
    ∃ T : Fin 994 → Submodule K V, (∀ i, finrank K (T i) = 4) ∧
      180445 ≤ finrank K ↥((⨆ i, wedgePiece (outside (outside (X i) 0) 0) 3) ⊔
        ⨆ j, wedgePiece (((T j).map (LinearMap.inl K V K)).map
          (LinearMap.inl K (V × K) K)) 3) := by
  exact quartic_marked_prefix (s := 3) (m := 41) (t := 994) (r := 171962)
    (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) predecessor)

/-- Add quartic cofactors to a two-common-line marked prefix, using the
canonical forward tuple with its support fixed pointwise. -/
theorem quartic_marked_nonradial {s m t b r R P : ℕ} (hs : 1 ≤ s) (hm : 5 ≤ m)
    (ht : 0 < t) (hbpos : 0 < b)
    (cubic : s*(s*2-2+m) + (t-1)*4 + 12 < (s*2+m).choose 3)
    (hq : ∃ T : Fin t → Submodule K ((Ax s → K) × (Fin m → K)),
      (∀ i, finrank K (T i) = 4) ∧ r ≤ finrank K ↥(⨆ i, wedgePiece (T i) 3))
    (initial : R ≤ r + 2*(s*(s*2-2+m)+4*t) + (s*(2*(s*2-2+m)+1)-loss s))
    (major : 1+4*(s*2+2+m-4) ≤ P) (bound : 5 ≤ P)
    (cut : R + (b-1)*5 + P*4 < (s*2+2+m).choose 4) :
    let V := (((Ax s → K) × K) × K) × (Fin m → K)
    let X := (((forwardTuple K hs).addCommon.addCommon).withComplement m).planes
    ∃ (T : Fin t → Submodule K V) (Z : Fin b → Submodule K V),
      (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (Z i) = 5) ∧
      R + b*5 ≤ finrank K ↥((⨆ i, wedgePiece (X i) 3) ⊔
        (⨆ j, wedgePiece (T j) 3) ⊔ (⨆ j, powerPiece (Z j) 4)) := by
  let S := forwardTuple K (s := s) hs
  let A := Ax s → K
  let H := Fin m → K
  let B := (A × K) × K
  let V := B × H
  let X := (S.addCommon.addCommon.withComplement m).planes
  let Q := ⨆ i, wedgePiece (X i) 3
  let e : (((A × H) × K) × K) ≃ₗ[K] V :=
    ((insertCommonFactor (K := K) (H := A) (V := H)).prodCongr
      (LinearEquiv.refl K K)).trans insertCommonFactor
  have he (i : Fin s) : (outside (outside ((S.withComplement m).planes i) 0) 0).map
      e.toLinearMap = X i := by
    rw [show e.toLinearMap =
      (insertCommonFactor (K := K) (H := A × K) (V := H)).toLinearMap.comp
        (((insertCommonFactor (K := K) (H := A) (V := H)).prodCongr
          (LinearEquiv.refl K K)).toLinearMap) from rfl, Submodule.map_comp]
    let j := insertCommonFactor (K := K) (H := A) (V := H)
    have hof (U : Submodule K ((A × H) × K)) :
        (outside U 0).map (j.prodCongr (LinearEquiv.refl K K)).toLinearMap =
          outside (U.map j.toLinearMap) 0 := by
      simp only [outside, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
        ← Submodule.map_comp]
      congr 1
    rw [hof]
    have h₁ : (outside ((S.withComplement m).planes i) 0).map j.toLinearMap =
        (S.addCommon.withComplement m).planes i := S.withComplement_common_planes m i
    rw [h₁]
    exact S.addCommon.withComplement_common_planes m i
  obtain ⟨T,hd,rank⟩ := quartic_marked_prefix hs (by omega) ht cubic hq
  let f := LinearMap.inl K (A × H) K
  let g := LinearMap.inl K ((A × H) × K) K
  let T' (i : Fin t) := (((T i).map f).map g).map e.toLinearMap
  have hT (i : Fin t) : finrank K (T' i) = 4 := by
    rw [e.finrank_map_eq,
      ← (Submodule.equivMapOfInjective g LinearMap.inl_injective _).finrank_eq,
      ← (Submodule.equivMapOfInjective f LinearMap.inl_injective _).finrank_eq]
    exact hd i
  have newrank : R ≤ finrank K ↥(Q ⊔ ⨆ i, wedgePiece (T' i) 3) := by
    have eq := (extEquiv 4 e).finrank_map_eq
      ((⨆ i, wedgePiece (outside (outside ((S.withComplement m).planes i) 0) 0) 3) ⊔
        ⨆ j, wedgePiece (((T j).map f).map g) 3)
    have eqL : (⨆ i, wedgePiece (outside (outside ((S.withComplement m).planes i) 0) 0) 3).map
        (extEquiv 4 e).toLinearMap = Q := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv e _ 3).trans
        (congrArg (fun U => wedgePiece U 3) (he i))
    have eqR : (⨆ j, wedgePiece (((T j).map f).map g) 3).map
        (extEquiv 4 e).toLinearMap = ⨆ j, wedgePiece (T' j) 3 := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv e _ 3
    rw [Submodule.map_sup, eqL, eqR] at eq
    exact initial.trans (rank.trans_eq eq.symm)
  let F (i : Fin s) := S.addCommon.addCommon.planes i
  let basis (i : Fin s) : Basis (Fin 4) K (F i) :=
    (finBasis K (F i)).reindex (finCongr ((S.addCommon.addCommon).plane_dim i))
  have hb (i : Fin s) :
      Submodule.span K (Set.range fun j => ((basis i j : B), (0 : H))) = X i := by
    rw [show X i = (F i).map (LinearMap.inl K B H) from
      S.addCommon.addCommon.withComplement_planes m i]
    change Submodule.span K (Set.range ((LinearMap.inl K B H) ∘ (F i).subtype ∘ basis i)) = _
    rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span,
      Basis.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hbg := frozen_tangent_background (K := K) (H := H) (by decide : 0 < 3)
    (by rw [finrank_coord]; omega : 3+1 ≤ finrank K H) (fun i j => (basis i j : B))
  simp only [hb] at hbg
  have hn : finrank K V = s*2+2+m := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, finrank_coord,
      finrank_coord, Module.finrank_self]
  have hp (i : Fin t) : finrank K (wedgePiece (T' i) 3) ≤ P := by
    rw [finrank_tangent _ (hT i), hn]
    exact major
  obtain ⟨T'',Z,dimT,dimZ,h⟩ :=
    frozen_tangents_cofactors (p := 3) (t := b) (P := P) hbpos Q hbg.1 hbg.2
      (by rwa [finrank_coord]) T' hp bound newrank (by rwa [hn])
  exact ⟨T'',Z,fun i => (dimT i).trans (hT i),dimZ,h⟩

/-- Realize the historical pilot's full nonradial right subsystem with the
ordered marked group carried intact to the frozen support coordinates. -/
theorem quartic_marked_nonradial_5_46_10169 (K : Type u) [Field K] [Infinite K]
    (predecessor : AchievesRoot K ⟨4,43,1031⟩) :
    let V := (((Ax 3 → K) × K) × K) × (Fin 41 → K)
    let X := (((forwardTuple K (s := 3) (by decide)).addCommon.addCommon).withComplement 41).planes
    ∃ (T : Fin 994 → Submodule K V) (Z : Fin 5563 → Submodule K V),
      (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (Z i) = 5) ∧
      208260 ≤ finrank K ↥((⨆ i, wedgePiece (X i) 3) ⊔
        (⨆ j, wedgePiece (T j) 3) ⊔ (⨆ j, powerPiece (Z j) 4)) := by
  exact quartic_marked_nonradial (m := 41) (r := 171962) (R := 180445) (P := 181)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (quartic_product_prefix_of_achieves (by decide) (by decide) (by decide) predecessor)
    (by decide) (by decide) (by decide) (by decide)

omit [Infinite K] in
/-- Complementary duality identifies the ordered reverse tangent tuple
with the forward two-common-line quartic group, using one equivalence
on the entire correlated block. -/
theorem placed_reverseTangent_quartic_annihilator {V : Type u}
    [AddCommGroup V] [Module K V] {s a : ℕ} (hs : 3 ≤ s)
    (e : (Coordinates K (Ax s → K) a × (Fin 2 → K)) ≃ₗ[K] V) :
    let R := ((reverseTuple K (s := s) (by omega)).common a).withComplement 2
    let F := ((forwardTuple K (s := s) (by omega)).common 2).withComplement a
    OrbitRelated (⨆ i, wedgePiece (F.planes i) 3)
      (⨆ i, wedgePiece ((R.planes i).map e.toLinearMap).dualAnnihilator 3) := by
  let R := reverseTuple K (s := s) (by omega)
  let F := forwardTuple K (s := s) (by omega)
  let V' := (R.common a).withComplement 2
  let W := (F.common 2).withComplement a
  let f := productPairing (dualCoordinates K s).symm a 2
  refine ⟨f.trans e.symm.dualMap,?_⟩
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro i
  have hp := productPairing_planes R F (dualCoordinates K s).symm
    (reverse_forward_pairing (K := K) (s := s) (by omega)) a 2 i
  change (wedgePiece (W.planes i) 3).map
    (exteriorPower.map 4 (f.trans e.symm.dualMap).toLinearMap) =
      wedgePiece ((V'.planes i).map e.toLinearMap).dualAnnihilator 3
  rw [RankCertificate.map_wedgePiece_equiv]
  change wedgePiece ((W.planes i).map (e.symm.dualMap.toLinearMap.comp f.toLinearMap)) 3 = _
  rw [Submodule.map_comp, hp, annihilator_map_between]

/-- The height-four reverse tangent split with its actual quartic dual model. -/
theorem reverseTangent_quartic_replay_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {s a : ℕ} (hs : 3 ≤ s)
    (hn : finrank K H = s*2+a+2) :
    let k := (s*2-3)+a
    ∃ (M : SplitModel K H _ _
      (correlatedTemplateAt K (k+2) 4 .tangent true (.multi s))
      (correlatedTemplateAt K (k+2) 3 .cone true (.multi s))
      (s*((k+1)*4+1)-loss s) true)
      (W : Fin s → Submodule K H),
      (∀ i, finrank K (W i) = k+1) ∧ M.right = (⨆ i, wedgePiece (W i) k) ∧
      OrbitRelated
        (⨆ i, wedgePiece ((((forwardTuple K (s := s) (by omega)).common 2).withComplement a).planes i) 3)
        (⨆ i, wedgePiece (W i).dualAnnihilator 3) := by
  dsimp only
  let R := reverseTuple K (s := s) (by omega)
  let V := (R.common a).withComplement 2
  let M := R.tangentSplit a 2 4 (by decide) rfl
  let k := s*2-3+a
  have hp : R.tangentTemplate (q := k+2) (h := 4) (by dsimp [k]; omega) (by decide) =
      correlatedTemplateAt K (k+2) 4 .tangent true (.multi s) := by
    simp only [correlatedTemplateAt, reverseTemplateAt, ite_true, dite_eq_left hs]
    rw [dite_eq_left (show s*2-3+1 ≤ k+2 by dsimp [k]; omega)]
    rfl
  have hc : R.coneTemplate (q := k+2) (h := 3) (by dsimp [k]; omega) (by decide) =
      correlatedTemplateAt K (k+2) 3 .cone true (.multi s) := by
    simp only [correlatedTemplateAt, reverseTemplateAt, ite_true, dite_eq_left hs]
    rw [dite_eq_left (show s*2-3+2 ≤ k+2 by dsimp [k]; omega)]
    rfl
  let N : SplitModel K (Coordinates K (Ax s → K) a × (Fin 2 → K)) _ _
      (correlatedTemplateAt K (k+2) 4 .tangent true (.multi s))
      (correlatedTemplateAt K (k+2) 3 .cone true (.multi s))
      (s*((k+1)*4+1)-loss s) true :=
    ⟨M.left,M.right,hp ▸ M.parentOrbit,M.right_dim,fun h => hc ▸ M.childOrbit h⟩
  let e : (Coordinates K (Ax s → K) a × (Fin 2 → K)) ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ (by rw [V.ambient,hn]; omega)
  refine ⟨N.place e,fun i => (V.planes i).map e.toLinearMap,?_,?_,?_⟩
  · intro i
    rw [e.finrank_map_eq]
    exact V.plane_dim i
  · change (⨆ i, wedgePiece (V.planes i) k).map (exteriorPower.map (k+1) e.toLinearMap) = _
    simp only [Submodule.map_iSup,RankCertificate.map_wedgePiece_equiv]
    rfl
  · exact placed_reverseTangent_quartic_annihilator hs e


section SignedSlots

variable {V : Type u} {G : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [Infinite K] in
/-- Transport actual quartic mixed witnesses back to the signed split slots
and fill the radial slots. -/
theorem dual_quartic_right_moved_family {k a b α β r : ℕ}
    (hn : finrank K V = k+5)
    (X Y Z : Submodule K V) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (R : G → Submodule K (⋀[K]^(k+1) V))
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) (hd : (k+1)+4 = finrank K V)
    (h : ∃ g : G → V ≃ₗ[K] V, ∃ (T : Fin (a-α) → Submodule K (Dual K V))
        (C : Fin α → Submodule K (Dual K V)) (B : Fin (b-β) → Submodule K (Dual K V)),
      (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
        (∀ i, finrank K (B i) = 5) ∧ r ≤ finrank K ↥(
        (orbitSum R g).map (complementDuality vol hd).toLinearMap ⊔
          ((⨆ i, wedgePiece (T i) 3) ⊔ (⨆ i, wedgePiece (C i) 3)) ⊔
          (⨆ i, powerPiece (B i) 4))) :
    ∃ g : SplitSlots a b α β G → V ≃ₗ[K] V,
      min ((finrank K V).choose 4) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k) R) g) := by
  obtain ⟨marked, h⟩ := h
  let D := complementDuality vol hd
  obtain ⟨T,C,B,hT,hC,hB,hr⟩ := h
  let Q := (orbitSum R marked).map D.toLinearMap
  let P := Q ⊔ ((⨆ i, wedgePiece (T i) 3) ⊔ (⨆ i, wedgePiece (C i) 3)) ⊔
    ⨆ i, powerPiece (B i) 4
  have hP : r ≤ finrank K P := hr
  have hdual := Subspace.dual_finrank_eq (K := K) (V := V)
  obtain ⟨W,hW,hw⟩ := radial_padding (by omega : 4 ≤ finrank K (Dual K V)) P β
  rw [exteriorPower.finrank_eq,hdual] at hw
  have hdim (S : Submodule K (Dual K V)) : finrank K S.dualCoannihilator = k+5-finrank K S := by
    have he := Subspace.finrank_add_finrank_dualCoannihilator_eq S
    omega
  choose gx hgx using fun i => exists_equiv_map_plane X (C i).dualCoannihilator
    (by rw [hX,hdim,hC]; omega)
  choose gt hgt using fun i => exists_equiv_map_plane Y (T i).dualCoannihilator
    (by rw [hY,hdim,hT]; omega)
  choose gr hgr using fun i => exists_equiv_map_plane Y (W i).dualCoannihilator
    (by rw [hY,hdim,hW]; omega)
  choose gb hgb using fun i => exists_equiv_map_plane Z (B i).dualCoannihilator
    (by rw [hZ,hdim,hB]; omega)
  let g : SplitSlots a b α β G → V ≃ₗ[K] V := splitSlots gx gt gr gb marked
  refine ⟨g,?_⟩
  let S := orbitSum (splitSlots (a := a) (b := b) (α := α) (β := β)
    (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k) (fun _ => powerPiece Y (k+1))
    (fun _ => wedgePiece Z k) R) g
  have eC (i) : (moved (powerPiece X (k+1)) (gx i)).map D.toLinearMap = wedgePiece (C i) 3 := by
    unfold moved
    rw [powerPiece_map_linear,hgx]
    change (powerPiece (C i).dualCoannihilator (k+1)).map (complementDuality vol hd).toLinearMap = _
    rw [map_cofactor_complementDuality vol hd _ (by rw [hdim,hC]; omega),
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  have eT (i) : (moved (wedgePiece Y k) (gt i)).map D.toLinearMap = wedgePiece (T i) 3 := by
    unfold moved
    rw [RankCertificate.map_wedgePiece_equiv,hgt]
    change (wedgePiece (T i).dualCoannihilator k).map (complementDuality vol hd).toLinearMap = _
    rw [map_tangent_complementDuality vol hd _ (by rw [hdim,hT]; omega),
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  have eW (i) : (moved (powerPiece Y (k+1)) (gr i)).map D.toLinearMap = powerPiece (W i) 4 := by
    unfold moved
    rw [powerPiece_map_linear,hgr]
    change (powerPiece (W i).dualCoannihilator (k+1)).map (complementDuality vol hd).toLinearMap = _
    rw [map_radial_complementDuality vol hd _ (by rw [hdim,hW]; omega),
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  have eB (i) : (moved (wedgePiece Z k) (gb i)).map D.toLinearMap = powerPiece (B i) 4 := by
    unfold moved
    rw [RankCertificate.map_wedgePiece_equiv,hgb]
    change (wedgePiece (B i).dualCoannihilator k).map (complementDuality vol hd).toLinearMap = _
    rw [map_cone_complementDuality vol hd _ (by rw [hdim,hB]; omega),
      Subspace.dualCoannihilator_dualAnnihilator_eq]
  have he : S.map D.toLinearMap = P ⊔ ⨆ i, powerPiece (W i) 4 := by
    dsimp only [S]
    rw [orbitSum_splitSlots]
    simp only [g,splitSlots,Submodule.map_sup,Submodule.map_iSup,eC,eT,eW,eB]
    dsimp only [P,Q,orbitSum]
    rw [Submodule.map_iSup]
    ac_rfl
  change _ ≤ finrank K S
  rw [← D.finrank_map_eq S,he,hw]
  exact min_le_min le_rfl (Nat.add_le_add_right hP β)


omit [Infinite K] in
/-- Dualize a family of actual tangent tuples, with a single pre-dual
automorphism per marked slot even when a slot contains several planes. -/
theorem dual_quartic_right_tangent_family {k a b α β r : ℕ} {I : G → Type*}
    (hn : finrank K V = k+5)
    (X Y Z : Submodule K V) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (W : ∀ j, I j → Submodule K V) (hW : ∀ j i, finrank K (W j i) = k+1)
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K) (hd : (k+1)+4 = finrank K V)
    (h : ∃ g : G → Dual K V ≃ₗ[K] Dual K V, ∃ (T : Fin (a-α) → Submodule K (Dual K V))
        (C : Fin α → Submodule K (Dual K V)) (B : Fin (b-β) → Submodule K (Dual K V)),
      (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
        (∀ i, finrank K (B i) = 5) ∧ r ≤ finrank K ↥(
        orbitSum (fun j => ⨆ i, wedgePiece (W j i).dualAnnihilator 3) g ⊔
          ((⨆ i, wedgePiece (T i) 3) ⊔ (⨆ i, wedgePiece (C i) 3)) ⊔
          (⨆ i, powerPiece (B i) 4))) :
    ∃ g : SplitSlots a b α β G → V ≃ₗ[K] V,
      min ((finrank K V).choose 4) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X (k+1)) (fun _ => wedgePiece Y k)
          (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
          (fun j => ⨆ i, wedgePiece (W j i) k)) g) := by
  obtain ⟨g,hg⟩ := h
  choose f hf using fun j => tangent_tuple_dual_orbit vol hd (W j) (hW j) (g j)
  apply dual_quartic_right_moved_family hn X Y Z hX hY hZ _ vol hd
  refine ⟨f,?_⟩
  have he : (orbitSum (fun j => ⨆ i, wedgePiece (W j i) k) f).map
      (complementDuality vol hd).toLinearMap =
      orbitSum (fun j => ⨆ i, wedgePiece (W j i).dualAnnihilator 3) g := by
    simp only [orbitSum,Submodule.map_iSup]
    apply iSup_congr
    intro j
    simpa only [moved,Submodule.map_iSup,RankCertificate.map_wedgePiece_equiv] using hf j
  rwa [he]

end SignedSlots

private def pilotBlocks : List BlockMultiplicity := [⟨.multi 3, 1⟩]
private def pilotR1 : MixedState := ⟨46, 3, 0, 4603, pilotBlocks, .cone, true, 0⟩
private def pilotRight : RightSystem := ⟨211876, [(994, 181), (0, 46), (5563, 5), (1, 531)], 3609, -7⟩

omit [Infinite K] in
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- Assemble a checked height-four reverse tangent split from its ordered
quartic annihilator model. Shrink the proxies assigned to cone slots after the
common-line and cofactor ranks have been realized. -/
theorem quartic_marked_signed_from_model {s m a b α β r : ℕ} [CharZero K] (hsize : 1 ≤ s) (block : LocalBlock)
    (offset el : ℤ) (child : MixedState) (right : RightSystem) :
    let k := s*2-3+m
    let bs : List BlockMultiplicity := [⟨block, 1⟩]
    let R : MixedState := ⟨k+2, 4, a, b, bs, .tangent, true, offset⟩
    let step : InternalStep := ⟨α, β, el⟩
    let ps : List (BlockMultiplicity × Projection) :=
      [(⟨block, 1⟩, ⟨s*((k+2)*4+1)-loss s, s*4, s*((k+1)*4+1)-loss s, true⟩)]
    (let H := Coord K (k+5)
     ∃ (M : SplitModel K H _ _
        (correlatedTemplateAt K (k+2) 4 .tangent true block)
        (correlatedTemplateAt K (k+2) 3 .cone true block)
        (s*((k+1)*4+1)-loss s) true)
      (W : Fin s → Submodule K H),
      (∀ i, finrank K (W i) = k+1) ∧ M.right = (⨆ i, wedgePiece (W i) k) ∧
      OrbitRelated
        (⨆ i, wedgePiece ((((forwardTuple K hsize).common 2).withComplement m).planes i) 3)
        (⨆ i, wedgePiece (W i).dualAnnihilator 3)) →
    s*2+m+2 = k+5 →
    R.correlatedSupported = true →
    R.projections = some ps →
    step.checkCore R = some (child,right) →
    min (capacity (k+1) 4) right.nominal ≤ min ((k+5).choose 4) (r+β) →
    (let V := (((Ax s → K) × K) × K) × (Fin m → K)
     let X := (((forwardTuple K (s := s) (by omega)).addCommon.addCommon).withComplement m).planes
     ∃ (T : Fin (a-α+α) → Submodule K V) (Z : Fin (b-β) → Submodule K V),
       (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (Z i) = 5) ∧
       r+α*(1+4*(s*2+2+m-4)-(s*2+2+m-3)) ≤ finrank K ↥((⨆ i, wedgePiece (X i) 3) ⊔
         (⨆ j, wedgePiece (T j) 3) ⊔ (⨆ j, powerPiece (Z j) 4))) →
    CorrelatedAchieves K child → CorrelatedAchieves K R := by
  intro k bs R step ps model dims hs hp core target witness left
  let V := Coord K (k+5)
  have hn : finrank K V = k+5 := finrank_coord K _
  have dim : finrank K V = s*2+m+2 := hn.trans dims.symm
  obtain ⟨M,W,hw,hM,hQ⟩ := model
  let G := ProjectionSlots ps
  let first : Fin ps.length := ⟨0, Nat.zero_lt_succ 0⟩
  let MM (i : Fin ps.length) : SplitModel K V _ _
      (correlatedTemplateAt K (k+2) 4 .tangent true (ps.get i).1.block)
      (correlatedTemplateAt K (k+2) 3 .cone true (ps.get i).1.block)
      (ps.get i).2.right (ps.get i).2.continues := by
    have e : i = first := Fin.ext (by change i.val = 0; have hi := i.isLt; change i.val < 1 at hi; omega)
    subst i
    dsimp [ps, first]
    exact M
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := V) (k+2) (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := V) (k+1) (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := V) k (by omega)
  let vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq, Nat.choose_self, finrank_self])
  let D := Dual K V
  obtain ⟨e,he⟩ := hQ
  obtain ⟨T,B,dimT,dimB,rank⟩ := witness
  let T' (i : Fin (a-α+α)) := (T i).map e.toLinearMap
  let B' (i : Fin (b-β)) := (B i).map e.toLinearMap
  have h : ∃ g : G → D ≃ₗ[K] D,
      ∃ (T : Fin (a-α) → Submodule K D) (C : Fin α → Submodule K D)
        (B : Fin (b-β) → Submodule K D),
        (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
        (∀ i, finrank K (B i) = 5) ∧ r ≤ finrank K ↥(
        orbitSum (fun _ : G => ⨆ i, wedgePiece (W i).dualAnnihilator 3) g ⊔
          ((⨆ i, wedgePiece (T i) 3) ⊔ (⨆ i, wedgePiece (C i) 3)) ⊔
          (⨆ i, powerPiece (B i) 4)) := by
    let : Nonempty G := ⟨⟨first, ⟨0, Nat.zero_lt_succ 0⟩⟩⟩
    let Q' : Submodule K (⋀[K]^4 D) := ⨆ i, wedgePiece (W i).dualAnnihilator 3
    let B'' : Submodule K (⋀[K]^4 D) := ⨆ i, powerPiece (B' i) 4
    let cost := 1+4*(finrank K D-4)-(finrank K D-3)
    have hD : finrank K D = s*2+2+m := by
      rw [Subspace.dual_finrank_eq, dim]
      omega
    have grow : r+α*cost ≤ finrank K ↥((Q' ⊔ B'') ⊔ ⨆ i, wedgePiece (T' i) 3) := by
      let P := (((Ax s → K) × K) × K) × (Fin m → K)
      let e' : P ≃ₗ[K] D := e
      let Q : Submodule K (⋀[K]^4 P) :=
        ⨆ i, wedgePiece ((((forwardTuple K (s := s) (by omega)).common 2).withComplement m).planes i) 3
      have hQ' : Q.map (exteriorPower.map 4 e'.toLinearMap) =
          ⨆ i, wedgePiece (W i).dualAnnihilator 3 := he
      have hT : (⨆ i : Fin (a-α+α), wedgePiece (T i) 3).map
          (exteriorPower.map 4 e'.toLinearMap) = ⨆ i, wedgePiece (T' i) 3 := by
        rw [Submodule.map_iSup]
        exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv e' (T i) 3
      have hB : (⨆ i : Fin (b-β), powerPiece (B i) 4).map
          (exteriorPower.map 4 e'.toLinearMap) = ⨆ i, powerPiece (B' i) 4 := by
        rw [Submodule.map_iSup]
        exact iSup_congr fun i => powerPiece_map_linear e'.toLinearMap (B i) 4
      have hr := (extEquiv 4 e').finrank_map_eq
        (Q ⊔ (⨆ i, wedgePiece (T i) 3) ⊔ (⨆ i, powerPiece (B i) 4))
      rw [show (extEquiv 4 e').toLinearMap = exteriorPower.map 4 e'.toLinearMap from rfl,
        Submodule.map_sup, Submodule.map_sup, hQ', hT, hB] at hr
      have hconv : r+α*cost ≤ finrank K ↥(Q' ⊔ (⨆ i, wedgePiece (T' i) 3) ⊔ B'') := by
        dsimp only [cost]
        rw [hD]
        exact rank.trans_eq hr.symm
      rwa [sup_right_comm]
    obtain ⟨TA,TC,da,dc,hr⟩ := quartic_shrink_cone_slots (a := a-α) (c := α)
      (R := r) (Q' ⊔ B'') T' (fun i => (e.finrank_map_eq _).trans (dimT i)) grow
    refine ⟨fun _ => LinearEquiv.refl K D,TA,TC,B',da,dc,
      fun i => (e.finrank_map_eq _).trans (dimB i),?_⟩
    rw [orbitSum, iSup_const]
    change r ≤ finrank K ↥(Q'.map (exteriorPower.map 4 LinearMap.id) ⊔
      ((⨆ i, wedgePiece (TA i) 3) ⊔ ⨆ i, wedgePiece (TC i) 3) ⊔ B'')
    rw [exteriorPower.map_id, Submodule.map_id]
    rwa [sup_right_comm]
  have wr := dual_quartic_right_tangent_family (G := G) (a := a) (b := b)
    (α := α) (β := β) (k := k) hn X Y Z hX hY hZ (fun _ : G => W) (fun _ => hw)
    vol (by rw [hn]) h
  have eq : (fun _ : G => ⨆ i, wedgePiece (W i) k) = fun z => (MM z.1).right := by
    funext z
    have zi : z.1 = first := Fin.ext (by change z.1.val = 0; have hi := z.1.isLt; change z.1.val < 1 at hi; omega)
    rw [zi]
    dsimp [MM]
    exact hM.symm
  rw [hn,eq] at wr
  exact InternalStep.sound_correlated_core (k := k) (h := 4) hn hs hp core
    MM X Y Z hX hY hZ (by
      obtain ⟨g, hg⟩ := wr
      exact ⟨g, target.trans hg⟩) left

omit [Infinite K] in
/-- Replay the single reverse MULTI block in its canonical quartic orbit. -/
theorem quartic_marked_signed_single {s m a b α β r : ℕ} [CharZero K] (hsize : 3 ≤ s)
    (offset el : ℤ) (child : MixedState) (right : RightSystem) :
    let k := s*2-3+m
    let bs : List BlockMultiplicity := [⟨.multi s, 1⟩]
    let R : MixedState := ⟨k+2, 4, a, b, bs, .tangent, true, offset⟩
    let step : InternalStep := ⟨α, β, el⟩
    let ps : List (BlockMultiplicity × Projection) :=
      [(⟨.multi s, 1⟩, ⟨s*((k+2)*4+1)-loss s, s*4, s*((k+1)*4+1)-loss s, true⟩)]
    R.correlatedSupported = true →
    R.projections = some ps →
    step.checkCore R = some (child,right) →
    min (capacity (k+1) 4) right.nominal ≤ min ((k+5).choose 4) (r+β) →
    (let V := (((Ax s → K) × K) × K) × (Fin m → K)
     let X := (((forwardTuple K (s := s) (by omega)).addCommon.addCommon).withComplement m).planes
     ∃ (T : Fin (a-α+α) → Submodule K V) (Z : Fin (b-β) → Submodule K V),
       (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (Z i) = 5) ∧
       r+α*(1+4*(s*2+2+m-4)-(s*2+2+m-3)) ≤ finrank K ↥((⨆ i, wedgePiece (X i) 3) ⊔
         (⨆ j, wedgePiece (T j) 3) ⊔ (⨆ j, powerPiece (Z j) 4))) →
    CorrelatedAchieves K child → CorrelatedAchieves K R := by
  dsimp only
  apply quartic_marked_signed_from_model (K := K) (by omega : 1 ≤ s) (.multi s) offset el child right
  · exact reverseTangent_quartic_replay_model (K := K) hsize (by rw [finrank_coord]; omega)
  · omega

/-- The literal historical R0 step for `(5,46,10169)`, including its
signed budget and radial padding. -/
theorem quartic_marked_signed_5_46_10169 (K : Type u) [Field K] [CharZero K]
    (predecessor : AchievesRoot K ⟨4,43,1031⟩)
    (child : CorrelatedAchieves K ⟨46, 3, 0, 4603, [⟨.multi 3, 1⟩], .cone, true, 0⟩) :
    CorrelatedAchieves K ⟨46, 4, 994, 9172, [⟨.multi 3, 1⟩], .tangent, true, -7⟩ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact quartic_marked_signed_single (K := K) (s := 3) (m := 41) (α := 0) (β := 3609)
    (r := 208260) (by decide) (-7) 0 pilotR1 pilotRight (by decide) rfl
    (by decide +kernel) (by decide) (quartic_marked_nonradial_5_46_10169 K predecessor) child

end
end BDD.GeneralDegree.CubicAlternative
