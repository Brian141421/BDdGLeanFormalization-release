module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.OrbitModels
import Mathlib.Tactic

/-! The tilted root block and its actual two trace orbits. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.FixedRectangular

open UnitTransfer SmallBlocks

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K H] [FiniteDimensional K V]

/-- One marked root slot consists of its whole ordered tuple and the actual
product subspace of the tangent sum before the exterior join. -/
structure RootBlock (K V : Type u) [Field K] [AddCommGroup V] [Module K V] (k m : ℕ) where
  piece : Submodule K ((⋀[K]^(k+3) V) × (⋀[K]^(k+2) V))
  basePlanes : Fin m → Submodule K V
  base_dim : ∀ i, finrank K (basePlanes i) = k+2
  rootPlanes : Fin m → Submodule K (V × K)
  root_dim : ∀ i, finrank K (rootPlanes i) = k+3
  right_eq : PureCone.rightTrace piece = ⨆ i, wedgePiece (basePlanes i) (k+1)
  joined : piece.map (join (k+2)) = ⨆ i, wedgePiece (rootPlanes i) (k+2)

variable {k s c l : ℕ} (S : Configuration K H (k+1) s c l) (e : (H×K) ≃ₗ[K] V)

/-- Equivariantly place the same tilted tuple and both exterior grades. -/
noncomputable def Configuration.rootBlock : RootBlock K V k (s+1) where
  piece := S.tilted.map ((extEquiv (k+3) e).prodCongr (extEquiv (k+2) e)).toLinearMap
  basePlanes i := (S.addComplement.planes i).map e.toLinearMap
  base_dim i := (e.finrank_map_eq _).trans (S.addComplement.plane_dim i)
  rootPlanes i := (S.rootPlanes i).map (e.prodCongr (LinearEquiv.refl K K)).toLinearMap
  root_dim i := ((e.prodCongr (LinearEquiv.refl K K)).finrank_map_eq _).trans (S.rootPlanes_dim i)
  right_eq := by
    rw [rightTrace_map_between, S.tilted_right, Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv e _ _
  joined := by
    rw [← join_map_subspace, S.tilted_map, Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv _ _ _

omit [FiniteDimensional K V] in
/-- The placed left kernel is exactly the transported enhanced seed piece. -/
theorem Configuration.rootBlock_left :
    PureCone.leftTrace (S.rootBlock e).piece =
      S.enhanced.map (exteriorPower.map (k+3) e.toLinearMap) := by
  change PureCone.leftTrace
    (S.tilted.map ((extEquiv (k+3) e).prodCongr (extEquiv (k+2) e)).toLinearMap) = _
  rw [leftTrace_map_between, S.tilted_left]
  rfl

/-- The right root trace after complement duality is in the orbit of the
tangent sum of the ordered annihilators of the same base planes. -/
theorem Configuration.rootBlock_right_dual {p : ℕ}
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K)
    (hd : (k+2)+(p+1) = finrank K V) :
    OrbitRelated (⨆ i, wedgePiece (S.addComplement.planes i).dualAnnihilator p)
      ((PureCone.rightTrace (S.rootBlock e).piece).map (complementDuality vol hd).toLinearMap) := by
  refine ⟨e.symm.dualMap, ?_⟩
  rw [(S.rootBlock e).right_eq, Submodule.map_iSup, Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [map_tangent_complementDuality vol hd _ ((S.rootBlock e).base_dim i),
    RankCertificate.map_wedgePiece_equiv]
  change wedgePiece ((S.addComplement.planes i).dualAnnihilator.map e.symm.dualMap.toLinearMap) p =
    wedgePiece (((S.addComplement.planes i).map e.toLinearMap).dualAnnihilator) p
  rw [annihilator_map_between]


theorem enhanced_normal_form (S : Configuration K H (k+1) s c l)
    {q h a b : ℕ} (hd : k+3 ≤ q) (hc : c ≤ h)
    (ha : a = q-(k+3)) (hb : b = h-c) (hdegree : k+a+3 = q)
    (hn : finrank K (Coordinates K H (a+b) × K) = q+h) :
    S.enhancedTemplate hd hc =
      changeDegree hdegree (placePiece (S.extended a b).enhanced hn) := by
  subst a b
  rfl

theorem dualTangent_normal_form (S : Configuration K H (k+1) s c l)
    {q h a b p : ℕ} (hd : c+1 ≤ q) (hc : k+2 ≤ h)
    (ha : a = h-(k+2)) (hb : b = q-c) (hp : p = q-1) (hdegree : p+1 = q)
    (hn : finrank K (Dual K (Coordinates K H (a+b))) = q+h) :
    S.dualTangentTemplate hd hc = changeDegree hdegree
      (placePiece (⨆ i, wedgePiece ((S.extended a b).planes i).dualAnnihilator p) hn) := by
  subst a b p
  rfl

/-- Place an arbitrary root block and compare both traces with exactly the
fixed templates of the two children. The right template uses the same
primal extension with one more complementary coordinate. -/
theorem Configuration.extended_root_model (S : Configuration K H (k+1) s c l) (a b : ℕ)
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K)
    (hd : (k+a+2)+(c+b+1) = finrank K V) :
    ∃ B : RootBlock K V (k+a) (s+1),
      OrbitRelated (PureCone.leftTrace B.piece)
        (S.enhancedTemplate (q := k+a+3) (h := c+b) (by omega) (by omega)) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hd).toLinearMap)
        (S.dualTangentTemplate (q := c+b+1) (h := k+a+2) (by omega) (by omega)) := by
  let E := S.extended a b
  have hdim : finrank K (Coordinates K H (a+b) × K) = finrank K V := by
    rw [Module.finrank_prod, Module.finrank_self, E.ambient, ← hd]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  refine ⟨E.rootBlock e, ?_, ?_⟩
  · rw [E.rootBlock_left e]
    refine (OrbitRelated.symm ⟨e,rfl⟩).trans ?_
    have hn : finrank K (Coordinates K H (a+b) × K) = (k+a+3)+(c+b) := by
      rw [hdim, ← hd]
      omega
    rw [enhanced_normal_form S _ _ (show a = k+a+3-(k+3) by omega)
      (show b = c+b-c by omega) rfl hn]
    exact placePiece_related _ hn
  · refine (E.rootBlock_right_dual e vol hd).symm.trans ?_
    have hn : finrank K (Dual K (Coordinates K H (a+(b+1)))) = (c+b+1)+(k+a+2) := by
      rw [Subspace.dual_finrank_eq]
      exact hdim.trans (hd.symm.trans (Nat.add_comm _ _))
    rw [dualTangent_normal_form S _ _ (show a = k+a+2-(k+2) by omega)
      (show b+1 = c+b+1-c by omega) (show c+b = c+b+1-1 by omega) rfl hn]
    exact placePiece_related _ hn


theorem Configuration.root_model {j p : ℕ}
    (hq : k ≤ j) (hh : c ≤ p)
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K)
    (hd : (j+2)+(p+1) = finrank K V) :
    ∃ B : RootBlock K V j (s+1),
      OrbitRelated (PureCone.leftTrace B.piece)
        (S.template (j+3) p .enhanced false) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hd).toLinearMap)
        (S.template (p+1) (j+2) .tangent true) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hh
  simpa only [Configuration.template,
    dite_eq_left (show k+3 ≤ k+a+3 by omega), dite_eq_left (show c ≤ c+b by omega),
    dite_eq_left (show c+1 ≤ c+b+1 by omega), dite_eq_left (show k+2 ≤ k+a+2 by omega)]
      using S.extended_root_model a b vol hd

/-- The canonical trace comparison is uniform over the four fixed labels.
The ambient and the degrees are independent of the choice of seed. -/
theorem fixed_root_model (L : Type u) [Field L] [CharZero L] {W : Type u}
    [AddCommGroup W] [Module L W] [FiniteDimensional L W]
    {j p : ℕ} {label : LocalBlock} (hf : label.fixed = true)
    (hq : label.shape.degree+1 ≤ j+3) (hh : label.shape.height+1 ≤ p+1)
    (vol : (⋀[L]^(finrank L W) W) ≃ₗ[L] L)
    (hd : (j+2)+(p+1) = finrank L W) :
    ∃ B : RootBlock L W j label.shape.planes,
      OrbitRelated (PureCone.leftTrace B.piece)
        (fixedTemplateAt L (j+3) p .enhanced false label) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hd).toLinearMap)
        (fixedTemplateAt L (p+1) (j+2) .tangent true label) := by
  cases label with
  | unit =>
    exact (ofUnit (UnitTransfer.seedConfiguration L)).root_model
      (by simp [LocalBlock.shape] at hq; omega) (by simp [LocalBlock.shape] at hh; omega) vol hd
  | five =>
    have h₁ : 1 ≤ j := by simp [LocalBlock.shape] at hq; omega
    have h₂ : 4 ≤ p := by simp [LocalBlock.shape] at hh; omega
    obtain ⟨B, hL, hR⟩ :=
      (ofThree (SmallBlocks.Five.configuration L)).root_model h₁ h₂ vol hd
    exact ⟨B, by simpa [fixedTemplateAt] using hL, by simpa [fixedTemplateAt] using hR⟩
  | two =>
    exact (ofThree (SmallBlocks.Two.configuration L)).root_model
      (by simp [LocalBlock.shape] at hq; omega) (by simp [LocalBlock.shape] at hh; omega) vol hd
  | four =>
    exact (four L).root_model
      (by simp [LocalBlock.shape] at hq; omega) (by simp [LocalBlock.shape] at hh; omega) vol hd
  | multi _ | reverseMulti _ => contradiction

end
end BDD.GeneralDegree.FixedRectangular
