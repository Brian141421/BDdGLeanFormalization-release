module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.RootModel
import Mathlib.Tactic

/-! Placed genuine local products for fixed rectangular replay. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.FixedRectangular

open UnitTransfer SmallBlocks

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K H] [FiniteDimensional K V]

/-- A product in the two exterior grades before joining, with orbit comparisons
to the checked parent and, where relevant, to the retained child. -/
structure SplitModel (K H V W : Type u) [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {k : ℕ}
    (parent : Submodule K (⋀[K]^(k+2) V)) (child : Submodule K (⋀[K]^(k+2) W))
    (rightRank : ℕ) (continues : Bool) where
  left : Submodule K (⋀[K]^(k+2) H)
  right : Submodule K (⋀[K]^(k+1) H)
  parentOrbit : OrbitRelated (H := H×K) (V := V) (p := k+2)
    ((left.prod right).map (join (H := H) (k+1))) parent
  right_dim : finrank K right = rightRank
  childOrbit : continues = true → OrbitRelated (H := H) (V := W) (p := k+2) left child

variable {W U : Type u} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- An arbitrary ambient placement preserves a local split product and both
of its geometric orbit comparisons. -/
noncomputable def SplitModel.place {k r : ℕ} {keep : Bool}
    {parent : Submodule K (⋀[K]^(k+2) V)} {child : Submodule K (⋀[K]^(k+2) W)}
    (M : SplitModel K H V W parent child r keep) (e : H ≃ₗ[K] U) :
    SplitModel K U V W parent child r keep where
  left := M.left.map (exteriorPower.map (k+2) e.toLinearMap)
  right := M.right.map (exteriorPower.map (k+1) e.toLinearMap)
  parentOrbit := by
    apply OrbitRelated.trans ?_ M.parentOrbit
    apply OrbitRelated.symm
    refine ⟨e.prodCongr (LinearEquiv.refl K K), ?_⟩
    rw [join_map_subspace]
    congr 1
    exact LinearMap.prodMap_map_prod (extEquiv (k+2) e).toLinearMap
      (extEquiv (k+1) e).toLinearMap M.left M.right
  right_dim := ((extEquiv (k+1) e).finrank_map_eq M.right).trans M.right_dim
  childOrbit hk := (OrbitRelated.symm ⟨e,rfl⟩).trans (M.childOrbit hk)

theorem dualCone_normal_form {k s c l : ℕ} (S : Configuration K H (k+1) s c l)
    {q h a b p : ℕ} (hd : c+2 ≤ q) (hc : k+2 ≤ h+1)
    (ha : a = h+1-(k+2)) (hb : b = q-1-c) (hp : p = q-1) (hdegree : p+1 = q)
    (hn : finrank K (Dual K (Coordinates K H (a+b))) = q+h) :
    S.dualConeTemplate hd hc = changeDegree hdegree
      (placePiece (⨆ i, wedgePiece ((S.extended a b).planes i).dualAnnihilator p) hn) := by
  subst a b p
  rfl

/-- Common-line removal for the canonical dual cone, in the actual ordered
annihilator tuple. The primal construction appends a complementary line. -/
noncomputable def Configuration.dualCone_split {k s c l : ℕ} (S : Configuration K H (k+1) s c l)
    (a b : ℕ) :
    SplitModel K (Dual K (Coordinates K H (a+b))) (Coord K (c+b+2+(k+a+1))) W
      (S.dualConeTemplate (q := c+b+2) (h := k+a+1) (by omega) (by omega))
      ⊥ ((s+1)*(k+a+2)) false := by
  let E := S.extended a b
  let X := Coordinates K H (a+b)
  let planes i := (E.planes i).dualAnnihilator
  have hplanes i : finrank K (planes i) = c+b := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (E.planes i)
    rw [E.ambient, E.plane_dim i] at h
    change finrank K (E.planes i).dualAnnihilator = _
    omega
  refine ⟨⊥, ⨆ i, wedgePiece (planes i) (c+b), ?_, ?_, by simp⟩
  · rw [← cone_common_line (c+b) planes (fun i => (hplanes i).le)]
    have hn : finrank K (Dual K (Coordinates K H (a+(b+1)))) = c+b+2+(k+a+1) := by
      rw [Subspace.dual_finrank_eq, (S.extended a (b+1)).ambient]
      omega
    rw [dualCone_normal_form S _ _ (show a = k+a+1+1-(k+2) by omega)
      (show b+1 = c+b+2-1-c by omega) (show c+b+1 = c+b+2-1 by omega) rfl hn]
    refine OrbitRelated.trans ?_ (placePiece_related _ hn)
    refine ⟨dualExtend (LinearEquiv.refl K (Dual K X)), ?_⟩
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv _ _ _).trans
      (congrArg (fun U => wedgePiece U (c+b+1)) (E.dual_append_common i))
  · let vol : (⋀[K]^(finrank K X) X) ≃ₗ[K] K :=
      LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
    rw [E.dual_cone_rank vol, Nat.mul_comm]


/-- A dual tangent splits into the canonical retained cone and the tangent
sum of the same ordered annihilator planes. -/
noncomputable def Configuration.dualTangent_split {k s c l : ℕ}
    (S : Configuration K H (k+1) s c l) (a b : ℕ) :
    SplitModel K (Dual K (Coordinates K H (a+(b+1))))
      (Coord K (c+b+2+(k+a+2))) (Coord K (c+b+2+(k+a+1)))
      (S.dualTangentTemplate (q := c+b+2) (h := k+a+2) (by omega) (by omega))
      (S.dualConeTemplate (q := c+b+2) (h := k+a+1) (by omega) (by omega))
      ((s+1)*((c+b+1)*(k+a+2)+1)-l) true := by
  let E := S.extended a (b+1)
  let X := Coordinates K H (a+(b+1))
  let planes i := (E.planes i).dualAnnihilator
  refine ⟨⨆ i, wedgePiece (planes i) (c+b+1), ⨆ i, wedgePiece (planes i) (c+b), ?_, ?_, ?_⟩
  · rw [← tangent_common_line (c+b) planes]
    have hn : finrank K (Dual K (Coordinates K H (a+(b+2)))) = c+b+2+(k+a+2) := by
      rw [Subspace.dual_finrank_eq, (S.extended a (b+2)).ambient]
      omega
    rw [dualTangent_normal_form S _ _ (show a = k+a+2-(k+2) by omega)
      (show b+2 = c+b+2-c by omega) (show c+b+1 = c+b+2-1 by omega) rfl hn]
    refine OrbitRelated.trans ?_ (placePiece_related _ hn)
    refine ⟨dualExtend (LinearEquiv.refl K (Dual K X)), ?_⟩
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv _ _ _).trans
      (congrArg (fun U => wedgePiece U (c+b+1)) (E.dual_append_common i))
  · let vol : (⋀[K]^(finrank K X) X) ≃ₗ[K] K :=
      LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
    have hr := E.dual_tangent_rank vol
    change finrank K ↥(⨆ i, wedgePiece (planes i) (c+b))+l =
      (s+1)*((k+a+2)*(c+b+1)+1) at hr
    rw [Nat.mul_comm (k+a+2) (c+b+1)] at hr
    exact Nat.eq_sub_of_add_eq hr
  · intro _
    have hn : finrank K (Dual K X) = c+b+2+(k+a+1) := by
      rw [Subspace.dual_finrank_eq, E.ambient]
      omega
    rw [dualCone_normal_form S _ _ (show a = k+a+1+1-(k+2) by omega)
      (show b+1 = c+b+2-1-c by omega) (show c+b+1 = c+b+2-1 by omega) rfl hn]
    exact placePiece_related _ hn


theorem cone_normal_form {k s c l : ℕ} (S : Configuration K H (k+1) s c l)
    {q h a b : ℕ} (hd : k+3 ≤ q) (hc : c ≤ h+1)
    (ha : a = q-(k+3)) (hb : b = h+1-c) (hdegree : k+a+3 = q)
    (hn : finrank K (Coordinates K H (a+b)) = q+h) :
    S.coneTemplate hd hc = changeDegree hdegree
      (placePiece (⨆ i, wedgePiece ((S.extended a b).planes i) (k+a+2)) hn) := by
  subst a b
  rfl

theorem tangent_normal_form {k s c l : ℕ} (S : Configuration K H (k+1) s c l)
    {q h a b : ℕ} (hd : k+2 ≤ q) (hc : c ≤ h)
    (ha : a = q-(k+2)) (hb : b = h-c) (hdegree : k+a+2 = q)
    (hn : finrank K (Coordinates K H (a+b)) = q+h) :
    S.tangentTemplate hd hc = changeDegree hdegree
      (placePiece (⨆ i, wedgePiece ((S.extended a b).planes i) (k+a+1)) hn) := by
  subst a b
  rfl

/-- The primal tangent products retain the canonical primal cone. -/
noncomputable def Configuration.tangent_split {k s c l : ℕ}
    (S : Configuration K H (k+1) s c l) (a b h : ℕ) (hpos : 1 ≤ h) (eh : c+b = h) :
    SplitModel K (Coordinates K H (a+b))
      (Coord K (k+a+3+h)) (Coord K (k+a+3+(h-1)))
      (S.tangentTemplate (q := k+a+3) (h := h) (by omega) (by omega))
      (S.coneTemplate (q := k+a+3) (h := h-1) (by omega) (by omega))
      ((s+1)*((k+a+2)*h+1)-l) true := by
  let E := S.extended a b
  refine ⟨⨆ i, wedgePiece (E.planes i) (k+a+2), ⨆ i, wedgePiece (E.planes i) (k+a+1),
    ?_, ?_, ?_⟩
  · rw [← E.tangent_addCommonLine]
    have hn : finrank K (Coordinates K H (a+1+b)) = k+a+3+h := by
      rw [(S.extended (a+1) b).ambient]
      omega
    rw [tangent_normal_form S _ _ (show a+1 = k+a+3-(k+2) by omega)
      (show b = h-c by omega) rfl hn]
    refine OrbitRelated.trans ?_ (placePiece_related _ hn)
    refine ⟨insertCommon a b, ?_⟩
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv _ _ _).trans
      (congrArg (fun U => wedgePiece U (k+a+2)) (S.insertCommon_planes a b i))
  · apply Nat.eq_sub_of_add_eq
    exact E.tangent.trans (congrArg (fun z => (s+1)*((k+a+2)*z+1)) eh)
  · intro _
    have hn : finrank K (Coordinates K H (a+b)) = k+a+3+(h-1) := by rw [E.ambient]; omega
    rw [cone_normal_form S _ _ (show a = k+a+3-(k+3) by omega)
      (show b = h-1+1-c by omega) rfl hn]
    exact placePiece_related _ hn

/-- Common-factor removal for the primal cone at arbitrary degree. -/
noncomputable def Configuration.cone_split {k s c l : ℕ}
    (S : Configuration K H (k+1) s c l) (a b h : ℕ) (eh : c+b=h+1) :
    SplitModel K (Coordinates K H (a+b))
      (Coord K (k+a+4+h)) W
      (S.coneTemplate (q := k+a+4) (h := h) (by omega) (by omega))
      ⊥ ((s+1)*(h+1)) false := by
  let E := S.extended a b
  refine ⟨⊥, ⨆ i, wedgePiece (E.planes i) (k+a+2), ?_, ?_, by simp⟩
  · rw [← E.cone_addCommonLine]
    have hn : finrank K (Coordinates K H (a+1+b)) = k+a+4+h := by
      rw [(S.extended (a+1) b).ambient]
      omega
    rw [cone_normal_form S _ _ (show a+1 = k+a+4-(k+3) by omega)
      (show b = h+1-c by omega) rfl hn]
    refine OrbitRelated.trans ?_ (placePiece_related _ hn)
    refine ⟨insertCommon a b, ?_⟩
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv _ _ _).trans
      (congrArg (fun U => wedgePiece U (k+a+3)) (S.insertCommon_planes a b i))
  · exact E.cone.trans (congrArg _ eh)

/-- The common enhanced product has zero retained trace and keeps the entire
enhanced space in the right grade. -/
noncomputable def Configuration.enhanced_split {k s c l : ℕ}
    (S : Configuration K H (k+1) s c l) (a b : ℕ) :
    SplitModel K (Coordinates K H (a+b) × K)
      (Coord K (k+a+4+(c+b))) W
      (S.enhancedTemplate (q := k+a+4) (h := c+b) (by omega) (by omega))
      ⊥ ((s+1)*(c+b+1)+l) false := by
  let E := S.extended a b
  refine ⟨⊥, E.enhanced, ?_, E.enhanced_rank, by simp⟩
  have hperm : OrbitRelated (H := (Coordinates K H (a+b) × K) × K)
      (V := (Coordinates K H (a+b) × K) × K) (p := k+a+4) (((⊥ : Submodule K (⋀[K]^(k+a+4) (Coordinates K H (a+b) × K))).prod
      E.enhanced).map (join (k+a+3))) E.addCommonLine.enhanced :=
    (OrbitRelated.symm ⟨exchangeLines, E.enhanced_addCommonLine⟩)
  have hcanonical : OrbitRelated (H := (Coordinates K H (a+b) × K) × K)
      (V := Coordinates K H (a+1+b) × K) (p := k+a+4)
      E.addCommonLine.enhanced (S.extended (a+1) b).enhanced :=
    ⟨(insertCommon a b).prodCongr (LinearEquiv.refl K K), S.insertCommon_enhanced a b⟩
  have hn : finrank K (Coordinates K H (a+1+b) × K) = k+a+4+(c+b) := by
    rw [Module.finrank_prod, Module.finrank_self, (S.extended (a+1) b).ambient]
    omega
  rw [enhanced_normal_form S _ _ (show a+1 = k+a+4-(k+3) by omega)
    (show b = c+b-c by omega) rfl hn]
  exact hperm.trans (hcanonical.trans (placePiece_related _ hn))

end
end BDD.GeneralDegree.FixedRectangular
