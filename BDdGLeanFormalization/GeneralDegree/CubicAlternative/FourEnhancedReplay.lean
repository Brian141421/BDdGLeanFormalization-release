module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardReplayModel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.FourTangentReplay
import Mathlib.Tactic

open Module Set exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks PacketData UnitTransfer FixedRectangular ExteriorOrbit

@[expose] public section

universe u

private theorem fourRadialExtra_top (K : Type u) [Field K] :
    (four K).radialExtra = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [exteriorPower.finrank_eq,finrank_coord]
  exact (four K).radial_relation

private theorem fourExtendedExtra {K : Type u} [Field K] (a : ℕ) :
    ((four K).extended 0 a).radialExtra =
      (⊤ : Submodule K (⋀[K]^2 (Ax 2 → K))).map
        (exteriorPower.map 2 (complementIncl (K := K) (H := Ax 2 → K) 0 a)) := by
  induction a with
  | zero =>
    change (four K).radialExtra =
      (⊤ : Submodule K (⋀[K]^2 (Ax 2 → K))).map
        (exteriorPower.map 2 (LinearMap.id : (Ax 2 → K) →ₗ[K] (Ax 2 → K)))
    rw [exteriorPower.map_id,Submodule.map_id,fourRadialExtra_top]
  | succ a ih =>
    let E := (four K).extended 0 a
    let f := LinearMap.inl K (Coordinates K (Ax 2 → K) (0+a)) K
    have step : E.addComplement.radialExtra = E.radialExtra.map (exteriorPower.map 2 f) := by
      unfold FixedRectangular.Configuration.radialExtra
      simp only [FixedRectangular.Configuration.addComplement,Submodule.map_sup,Submodule.map_iSup,
        powerPiece_map_linear,Submodule.map_span,← Set.range_comp]
      rfl
    change E.addComplement.radialExtra = _
    rw [step,show E.radialExtra = _ from ih]
    let j : (Ax 2 → K) →ₗ[K] Coordinates K (Ax 2 → K) (0+a) := complementIncl 0 a
    change ((⊤ : Submodule K (⋀[K]^2 (Ax 2 → K))).map (exteriorPower.map 2 j)).map
      (exteriorPower.map 2 f) = _
    rw [← Submodule.map_comp,← exteriorPower.map_comp]
    rfl

set_option maxHeartbeats 1200000 in
/-- Pair the fixed FOUR motion line with the nonzero difference of the
two forward directions. Both descriptions then have the same cubic rank. -/
theorem four_enhancement_orbit {K : Type u} [Field K] {a : ℕ} (ha : 1 ≤ a) :
    OrbitRelated ((four K).extended 0 a).enhanced
      ((PairFamily.forward (K := K) (s := 2) (by decide)).enhancement
        (forwardDirections (by omega : 2 ≤ a+1))) := by
  let B := Ax 2 → K
  let U := Coordinates K B (0+a)
  let V := B × (Fin (a+1) → K)
  let E := (four K).extended 0 a
  let F := PairFamily.forward (K := K) (s := 2) (by decide)
  let dir := forwardDirections (K := K) (by omega : 2 ≤ a+1)
  let w := dir 0 - dir 1
  have hw : w ≠ 0 := sub_ne_zero.mpr ((forwardDirections_injective _).ne (by decide))
  let inc : B →ₗ[K] U := complementIncl 0 a
  let put := inc.prodMap (LinearMap.id : K →ₗ[K] K)
  let put' : B × K →ₗ[K] V :=
    (LinearMap.id : B →ₗ[K] B).prodMap ((LinearMap.id : K →ₗ[K] K).smulRight w)
  have ip : Function.Injective put := by
    intro x y he
    have fst : inc x.1 = inc y.1 := congrArg Prod.fst he
    have snd : x.2 = y.2 := congrArg (fun z : U × K => z.2) he
    exact Prod.ext (complementIncl_injective 0 a fst) snd
  have ip' : Function.Injective put' := by
    intro x y he
    have fst : x.1 = y.1 := congrArg (fun z : V => z.1) he
    apply Prod.ext fst
    have hxy : x.2 • w = y.2 • w := congrArg Prod.snd he
    exact smul_left_injective K hw hxy
  have dims : finrank K (U × K) = finrank K V := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,finrank_coord,finrank_coord,E.ambient]
    omega
  obtain ⟨e,he⟩ := extend_embeddings (LinearEquiv.ofFinrankEq _ _ dims) put put' ip ip'
  have ebase (x : B) : e (inc x,0) = (x,0) := by
    have point := DFunLike.congr_fun he (x,0)
    change e (inc x,0) = (x,(0 : K) • w) at point
    simpa only [zero_smul] using point
  have eline : e (0,1) = ((0 : B),w) := by
    have point := DFunLike.congr_fun he ((0 : B),(1 : K))
    change e (inc 0,1) = ((0 : B),(1 : K) • w) at point
    simpa only [map_zero,one_smul] using point
  let embed := LinearMap.inl K B (Fin (a+1) → K)
  have comp : e.toLinearMap.comp ((LinearMap.inl K U K).comp inc) = embed :=
    LinearMap.ext ebase
  have planes (i : Fin 2) :
      (((E.planes i).map (LinearMap.inl K U K)).map e.toLinearMap) =
        (forwardPlanes K i).map embed := by
    rw [Configuration.extended_planes_map,← Submodule.map_comp,← Submodule.map_comp]
    change (Four.planes K i).map (e.toLinearMap.comp ((LinearMap.inl K U K).comp inc)) = _
    rw [comp,fourPlanes_forward]
  have ontoMotion (x : ⋀[K]^2 B) :
      exteriorPower.map 3 e.toLinearMap (join 2 (0,exteriorPower.map 2 inc x)) =
        wedgeRight 2 ((0 : B),w) (exteriorPower.map 2 embed x) := by
    have compAlg := DFunLike.congr_fun
      (ExteriorAlgebra.map_comp_map ((LinearMap.inl K U K).comp inc) e.toLinearMap) x.val
    have include_comp := DFunLike.congr_fun
      (ExteriorAlgebra.map_comp_map inc (LinearMap.inl K U K)) x.val
    apply Subtype.ext
    simp only [coe_map,coe_join,ZeroMemClass.coe_zero,includeAlgebra,map_zero,zero_add,
      map_mul,ExteriorAlgebra.map_apply_ι,coe_wedgeRight]
    change (ExteriorAlgebra.map e.toLinearMap)
        (ExteriorAlgebra.map (LinearMap.inl K U K) (ExteriorAlgebra.map inc x.val)) *
        ExteriorAlgebra.ι K (e (0,1)) =
      ExteriorAlgebra.map embed x.val * ExteriorAlgebra.ι K ((0 : B),w)
    change _ = _ at include_comp compAlg
    simpa only [eline,AlgHom.comp_apply,comp] using
      congrArg (fun z => z * ExteriorAlgebra.ι K ((0 : B),w))
        ((congrArg (ExteriorAlgebra.map e.toLinearMap) include_comp).trans compAlg)
  have motion (x : ⋀[K]^2 B) :
      wedgeRight 2 ((0 : B),w) (exteriorPower.map 2 embed x) ∈
        E.enhanced.map (exteriorPower.map 3 e.toLinearMap) := by
    rw [← ontoMotion]
    apply Submodule.mem_map_of_mem
    apply Submodule.mem_map_of_mem
    refine ⟨Submodule.zero_mem _,?_⟩
    rw [fourExtendedExtra]
    change exteriorPower.map 2 inc x ∈
      (⊤ : Submodule K (⋀[K]^2 B)).map (exteriorPower.map 2 inc)
    exact Submodule.mem_map_of_mem Submodule.mem_top
  have graded (i : Fin 2) : wedgePiece ((forwardPlanes K i).map embed) 2 ≤
      E.enhanced.map (exteriorPower.map 3 e.toLinearMap) := by
    rw [← planes,← RankCertificate.map_wedgePiece_equiv]
    apply Submodule.map_mono
    rw [ordinary_inside_template]
    apply Submodule.map_mono
    exact Submodule.prod_mono (le_iSup (fun i => wedgePiece (E.planes i) 2) i)
      (le_trans (le_iSup (fun i => powerPiece (E.planes i) 2) i) le_sup_left)
  have incl : F.enhancement dir ≤ E.enhanced.map (exteriorPower.map 3 e.toLinearMap) := by
    apply sup_le
    · apply iSup_le
      intro i
      have eq := (forwardTuple K (s := 2) (by decide : 1 ≤ 2)).withComplement_planes (a+1) i
      rw [eq]
      exact graded i
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change wedgeRight 2 ((0 : B),dir (F.i a)) (exteriorPower.map 2 embed (F.vector a)) -
        wedgeRight 2 ((0 : B),dir (F.j a)) (exteriorPower.map 2 embed (F.vector a)) ∈ _
      let z := exteriorPower.map 2 embed (F.vector a)
      have diff (x y : V) : wedgeRight 2 x z - wedgeRight 2 y z = wedgeRight 2 (x-y) z := by
        apply Subtype.ext
        simp only [Submodule.coe_sub,coe_wedgeRight,map_sub,mul_sub]
      rw [diff]
      have hv : F.i a ≠ F.j a := F.distinct a
      have one (i : Fin 2) : i = 0 ∨ i = 1 := by
        fin_cases i <;> decide
      rcases one (F.i a) with hi | hi <;> rcases one (F.j a) with hj | hj
      · exact (hv (hi.trans hj.symm)).elim
      · rw [hi,hj]
        have eq : ((0 : B),dir 0) - (0,dir 1) = (0,w) := Prod.ext (sub_zero 0) rfl
        rw [eq]
        exact motion (F.vector a)
      · rw [hi,hj]
        have eq : ((0 : B),dir 1) - (0,dir 0) = -((0 : B),w) := by
          apply Prod.ext
          · simp
          · exact (neg_sub _ _).symm
        rw [eq,show wedgeRight 2 (-((0 : B),w)) z = -(wedgeRight 2 ((0 : B),w) z) by
          apply Subtype.ext
          simp only [Submodule.coe_neg,coe_wedgeRight,map_neg,mul_neg]]
        exact Submodule.neg_mem _ (motion _)
      · exact (hv (hi.trans hj.symm)).elim
  refine ⟨e,Eq.symm (Submodule.eq_of_le_of_finrank_le incl ?_)⟩
  change finrank K (E.enhanced.map (extEquiv 3 e).toLinearMap) ≤ finrank K (F.enhancement dir)
  rw [(extEquiv 3 e).finrank_map_eq,E.enhanced_rank,
    F.enhancement_rank dir (forwardDirections_injective _)]
  rw [show loss 2 = 4 by decide]
  omega

set_option maxHeartbeats 850000 in
/-- The actual direct FOUR split has the forward size-two orbit,
while keeping the fixed archive tag and its own enhanced template. -/
theorem four_enhanced_replay_model {K H : Type u} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {h : ℕ}
    (hn : finrank K H = 3+h) (room : 3*2 ≤ finrank K H) :
    ∃ M : SplitModel K H _ _
      (correlatedTemplateAt K 4 h .enhanced false .four)
      (correlatedTemplateAt K 4 (h-1) .cone false .four)
      (2*(h+1)+4) false,
      OrbitRelated M.right (forwardCubicSpace (K := K) (H := H) (s := 2) (by decide) room) := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, h = 2+a := ⟨h-2,by omega⟩
  let B := Ax 2 → K
  let U := Coordinates K B (0+a) × K
  let E := (four K).extended 0 a
  let N := (four K).enhanced_split (W := Coord K (4+(2+a-1))) 0 a
  have eq : (four K).enhancedTemplate (q := 4) (h := 2+a) (by decide) (by omega) =
      correlatedTemplateAt K 4 (2+a) .enhanced false .four := by
    simp [correlatedTemplateAt,fixedTemplateAt,FixedRectangular.Configuration.template]
  let M : SplitModel K U _ _
      (correlatedTemplateAt K 4 (2+a) .enhanced false .four)
      (correlatedTemplateAt K 4 (2+a-1) .cone false .four)
      (2*(2+a+1)+4) false :=
    ⟨N.left,N.right,eq ▸ N.parentOrbit,N.right_dim,by simp⟩
  have dim : finrank K U = finrank K H := by
    change finrank K (Coordinates K B (0+a) × K) = _
    rw [Module.finrank_prod,E.ambient,Module.finrank_self,hn]
    omega
  let e : U ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ dim
  refine ⟨M.place e,?_⟩
  have toM : OrbitRelated (p := 3) M.right (M.place e).right := ⟨e,rfl⟩
  have fit : 2 ≤ a+1 := by omega
  have motion := four_enhancement_orbit (K := K) (a := a) (by omega)
  have canonical := forwardCubicSpace_related (K := K) (H := H) (s := 2) (by decide) fit
    (by rw [hn]; omega) room
  exact toM.symm.trans (motion.trans canonical)

end
end BDD.GeneralDegree.CubicAlternative
