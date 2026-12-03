module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.GroupedPacking
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.LocalChecks
import Mathlib.Tactic

/-! Grouped square terminals with the actual checked FOUR, FIVE and TWO orbit labels. -/

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.FixedRectangular

open SmallBlocks UnitTransfer

@[expose] public section

universe u
variable {K H X : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]

/-- Complement duality acts on an entire marked square tuple by the
contragredient of its one slot automorphism. -/
theorem dual_marked_square {k : ℕ} {I : Type*}
    (vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K) (hd : 2+(k+2) = finrank K H)
    (W : I → Submodule K H) (hW : ∀ i, finrank K (W i) = 3) (g : H ≃ₗ[K] H) :
    (⨆ i, powerPiece ((W i).map g.toLinearMap) 2).map (complementDuality vol hd).toLinearMap =
      moved (H := Dual K H) (V := Dual K H) (p := k+2)
        (⨆ i, wedgePiece (W i).dualAnnihilator (k+1)) g.symm.dualMap := by
  simp only [moved, Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [map_cofactor_complementDuality vol hd _ ((g.finrank_map_eq _).trans (hW i)),
    RankCertificate.map_wedgePiece_equiv, annihilator_map_equiv]

/-- The dual of a placed three-plane seed is the canonical dual cone.
The primal complement is adjoined by the same injection to every plane. -/
theorem packed_cone_orbit {t s c l k : ℕ}
    (S : Configuration K X (t+1) s c l) (hq : c ≤ k) (ha : t+2 ≤ 3)
    (hd : finrank K H = k+2+2) (f : Coordinates K X (3-(t+2)) →ₗ[K] H)
    (hf : Function.Injective f) :
    OrbitRelated (H := Dual K H) (V := Coord K (k+2+2)) (p := k+2)
      (⨆ i, wedgePiece (((S.common (3-(t+2))).planes i).map f).dualAnnihilator (k+1))
      (S.template (k+2) 2 .cone true) := by
  let a := 3-(t+2)
  let b := k+1-c
  have hn : finrank K (Coordinates K X (a+b)) = k+2+2 := by
    rw [(S.extended a b).ambient]
    dsimp [a,b]
    omega
  let e : H ≃ₗ[K] Coordinates K X (a+b) := LinearEquiv.ofFinrankEq _ _ (hd.trans hn.symm)
  have hD : finrank K (Dual K (Coordinates K X (a+b))) = k+2+2 :=
    Subspace.dual_finrank_eq.trans hn
  rw [Configuration.template, dite_eq_left (show c+2 ≤ k+2 by omega), dite_eq_left ha,
    dualCone_normal_form S _ _ (show a = 2+1-(t+2) from rfl)
      (show b = k+2-1-c by rfl) (show k+1 = k+2-1 by rfl) rfl hD]
  refine OrbitRelated.trans ?_ (placePiece_related _ hD)
  simp_rw [Configuration.extended_planes_map]
  exact embedded_dual_wedge_orbits e f _ hf (complementIncl_injective a b) _ _

/-- Full exterior rank on the dual side of a packed square filling, with the
ordinary planes and whole-block automorphisms all realized over the field. -/
theorem packed_dual_witness [Infinite K] {k n a b w u v : ℕ}
    (hH : finrank K H = k+2+2) (hn : finrank K H = n+2*a) (ha : a ≤ 1)
    (p : Packed4 n w u v) (hb : 3*(b+2*w+3*u+4*v) = n.choose 2)
    (e₄ : ((Fin 4 → K) × K) →ₗ[K] H) (e₅ : (Fin 7 → K) →ₗ[K] H) (e₂ : (Fin 9 → K) →ₗ[K] H)
    (he₄ : Function.Injective e₄) (he₅ : Function.Injective e₅) (he₂ : Function.Injective e₂) :
    MixedOrbitWitness (k+1) a b (capacity (k+2) 2)
      (Sum.elim (fun _ : Fin w => ⨆ i, wedgePiece ((Four.squarePlanes K i).map e₄).dualAnnihilator (k+1))
        (Sum.elim (fun _ : Fin u => ⨆ i, wedgePiece ((fivePlane K i).map e₅).dualAnnihilator (k+1))
          (fun _ : Fin v => ⨆ i, wedgePiece ((twoPlane K i).map e₂).dualAnnihilator (k+1)))) := by
  obtain ⟨T,C,g₄,g₅,g₂,hT,hC,hfill⟩ := packed_square_orbits4 hn ha p hb e₄ e₅ e₂ he₄ he₅ he₂
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  have hd : 2+(k+2) = finrank K H := (Nat.add_comm _ _).trans hH.symm
  let D := complementDuality vol hd
  let U₄ (i : Fin 2) := (Four.squarePlanes K i).map e₄
  let U₅ (i : Fin 3) := (fivePlane K i).map e₅
  let U₂ (i : Fin 4) := (twoPlane K i).map e₂
  have d₄ (i) : finrank K (U₄ i) = 3 := by
    rw [← (Submodule.equivMapOfInjective e₄ he₄ _).finrank_eq]
    change finrank K (outside (Four.planes K i) 0) = 3
    rw [exteriorPower.Hyperplane.finrank_outside,Four.plane_dim]
  have d₅ (i) : finrank K (U₅ i) = 3 :=
    (Submodule.equivMapOfInjective e₅ he₅ _).finrank_eq.symm.trans (fivePlane_dim K i)
  have d₂ (i) : finrank K (U₂ i) = 3 :=
    (Submodule.equivMapOfInjective e₂ he₂ _).finrank_eq.symm.trans (twoPlane_dim K i)
  have dt (i) : finrank K (T i).dualAnnihilator = k+2 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (T i)
    rw [hT i, hH] at h
    omega
  have dc (i) : finrank K (C i).dualAnnihilator = k+1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (C i)
    rw [hC i, hH] at h
    omega
  let g := Sum.elim (fun i => (g₄ i).symm.dualMap)
    (Sum.elim (fun i => (g₅ i).symm.dualMap) (fun i => (g₂ i).symm.dualMap))
  refine ⟨fun i => (T i).dualAnnihilator, fun i => (C i).dualAnnihilator, g, dt, dc, ?_⟩
  have hf := congrArg (Submodule.map D.toLinearMap) hfill
  have ho : (⊤ : Submodule K (⋀[K]^2 H)).map D.toLinearMap = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr D.surjective
  rw [ho] at hf
  simp only [Submodule.map_sup, Submodule.map_iSup] at hf
  have eT (i : Fin a) : (wedgePiece (T i) 1).map D.toLinearMap =
      wedgePiece (T i).dualAnnihilator (k+1) :=
    map_tangent_complementDuality vol hd _ (hT i)
  have eC (i : Fin b) : (powerPiece (C i) 2).map D.toLinearMap =
      wedgePiece (C i).dualAnnihilator (k+1) :=
    map_cofactor_complementDuality vol hd _ (hC i)
  simp only [eT,eC] at hf
  have ew (i : Fin w) :
      (fourSquare ((g₄ i).toLinearMap.comp e₄)).map D.toLinearMap =
        moved (H := Dual K H) (V := Dual K H) (p := k+2)
          (⨆ j, wedgePiece (U₄ j).dualAnnihilator (k+1)) (g₄ i).symm.dualMap := by
    simpa only [fourSquare,U₄,Submodule.map_comp] using dual_marked_square vol hd U₄ d₄ (g₄ i)
  have eu (i : Fin u) :
      (fiveSquare ((g₅ i).toLinearMap.comp e₅)).map D.toLinearMap =
        moved (H := Dual K H) (V := Dual K H) (p := k+2)
          (⨆ j, wedgePiece (U₅ j).dualAnnihilator (k+1)) (g₅ i).symm.dualMap := by
    simpa only [fiveSquare,U₅,Submodule.map_comp] using dual_marked_square vol hd U₅ d₅ (g₅ i)
  have ev (i : Fin v) :
      (twoSquare ((g₂ i).toLinearMap.comp e₂)).map D.toLinearMap =
        moved (H := Dual K H) (V := Dual K H) (p := k+2)
          (⨆ j, wedgePiece (U₂ j).dualAnnihilator (k+1)) (g₂ i).symm.dualMap := by
    simpa only [twoSquare,U₂,Submodule.map_comp] using dual_marked_square vol hd U₂ d₂ (g₂ i)
  simp only [ew,eu,ev] at hf
  have htop : ((⨆ i, wedgePiece (T i).dualAnnihilator (k+1)) ⊔
      (⨆ i, wedgePiece (C i).dualAnnihilator (k+1))) ⊔
        ExteriorOrbit.orbitSum
          (Sum.elim (fun _ : Fin w => ⨆ i, wedgePiece (U₄ i).dualAnnihilator (k+1))
            (Sum.elim (fun _ : Fin u => ⨆ i, wedgePiece (U₅ i).dualAnnihilator (k+1))
              (fun _ : Fin v => ⨆ i, wedgePiece (U₂ i).dualAnnihilator (k+1)))) g = ⊤ := by
    simpa only [ExteriorOrbit.orbitSum, moved, g, iSup_sum, Sum.elim_inl, Sum.elim_inr,
      sup_assoc] using hf
  change capacity (k+2) 2 ≤ finrank K _
  rw [htop,finrank_top,exteriorPower.finrank_eq,Subspace.dual_finrank_eq,hH]
  exact le_rfl

end
end BDD.GeneralDegree.FixedRectangular

namespace BDD.GeneralDegree

open FixedRectangular SmallBlocks UnitTransfer

@[expose] public section

theorem grouped_terminal_facts {s : MixedState} {allocation : List ℕ}
    (checked : Terminal.check s (.groupedSquare allocation) = true) :
    ∃ ps, s.projections = some ps ∧ s.validBudget ps = true ∧ s.dual = true ∧
      s.height = 2 ∧ s.tag = .cone ∧ s.tangents ≤ 1 ∧
      3*(s.cones+layerLoad s.blocks) = (s.degree+2-2*s.tangents).choose 2 ∧
      checkSquarePacking (s.degree+2-2*s.tangents) s.blocks allocation = true := by
  cases hp : s.projections with
  | none => simp [Terminal.check,hp,pure,Id.run] at checked
  | some ps =>
    simp only [Terminal.check,hp,pure,Id.run] at checked
    split at checked
    · contradiction
    · rename_i h
      have hv : s.validBudget ps = true ∧ s.offset = 0 := by simpa using h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨⟨⟨hd,hh,ht,ha,hb⟩,_⟩,hc⟩ := checked
      refine ⟨ps,rfl,hv.1,hd,hh,ht,ha,?_,hc⟩
      rw [Nat.choose_eq_fast_choose]
      simpa only [layerLoad,Nat.mul_comm] using hb

set_option maxHeartbeats 3000000 in
/-- A checked mixed FOUR/FIVE/TWO allocation has an actual full-rank
witness in the canonical fixed cone orbits. -/
theorem Terminal.groupedSquare_fixed_achieves {K : Type*} [Field K] [CharZero K]
    {s : MixedState} {allocation : List ℕ}
    (hs : s.fixedSupported = true)
    (hb : s.blocks.all (fun x => x.block.groupedFixed) = true)
    (checked : Terminal.check s (.groupedSquare allocation) = true) : FixedAchieves K s := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨ps,hps,hv,hd,hh,ht,ha,hball,hpack⟩ := grouped_terminal_facts checked
  have hdeg := (budget_facts hv).1
  obtain ⟨q,h,a,b,bs,tag,dual,off⟩ := s
  change h = 2 at hh
  change tag = .cone at ht
  change dual = true at hd
  change 2 ≤ q at hdeg
  subst h tag dual
  obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,by omega⟩
  let n := k+2+2-2*a
  let w := countLabel bs .four
  let u := countLabel bs .five
  let v := countLabel bs .two
  let H := Coord K (k+2+2)
  have hn : finrank K H = k+2+2 := finrank_coord K _
  have pp : Nonempty (Packed4 n w u v) := packed4_of_check hb hpack
  obtain ⟨p⟩ := pp
  have hₙ := p.dimension
  have hmax : n ≤ k+2+2 := Nat.sub_le _ _
  have hd : finrank K H = n+2*a := by
    rw [hn]
    change a ≤ 1 at ha
    dsimp [n]
    omega
  have count : 3*(b+2*w+3*u+4*v) = n.choose 2 := by
    change 3*(b+layerLoad bs) = n.choose 2 at hball
    rw [layerLoad_grouped hb] at hball
    change 3*(b+(2*w+3*u+4*v)) = n.choose 2 at hball
    simpa only [Nat.add_assoc] using hball
  let e0 : ((Fin 4 → K) × K) ≃ₗ[K] Coord K 5 :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  let e₄ : ((Fin 4 → K) × K) →ₗ[K] H :=
    (includeCoordinates K 5 (k+2+2)).comp e0.toLinearMap
  let e₅ : (Fin 7 → K) →ₗ[K] H := includeCoordinates K 7 (k+2+2)
  let e₂ : (Fin 9 → K) →ₗ[K] H := includeCoordinates K 9 (k+2+2)
  have he₄ : Function.Injective e₄ := (includeCoordinates_injective K (by omega)).comp e0.injective
  have he₅ : Function.Injective e₅ := includeCoordinates_injective K (by omega)
  have he₂ : Function.Injective e₂ := includeCoordinates_injective K (by omega)
  let G := Fin w ⊕ Fin u ⊕ Fin v
  let Q : G → Submodule K (⋀[K]^(k+2) (Dual K H)) :=
    Sum.elim (fun _ => ⨆ i, wedgePiece ((Four.squarePlanes K i).map e₄).dualAnnihilator (k+1))
      (Sum.elim (fun _ => ⨆ i, wedgePiece ((fivePlane K i).map e₅).dualAnnihilator (k+1))
        (fun _ => ⨆ i, wedgePiece ((twoPlane K i).map e₂).dualAnnihilator (k+1)))
  have wf : MixedOrbitWitness (k+1) a b (capacity (k+2) 2) Q :=
    packed_dual_witness hn hd ha p count e₄ e₅ e₂ he₄ he₅ he₂
  obtain ⟨f,hf⟩ := exists_grouped_slots_embedding bs
  let e : Dual K H ≃ₗ[K] H :=
    LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
  have models (z : G) : OrbitRelated (H := Dual K H) (V := H) (p := k+2)
      (Q z) (fixedTemplateAt K (k+2) 2 .cone true (bs.get (f z).1).block) := by
    rw [hf]
    rcases z with i|i|i
    · exact packed_cone_orbit (four K) (by omega) (by decide) hn e₄ he₄
    · have h := packed_cone_orbit (ofThree (SmallBlocks.Five.configuration K))
        (by omega) (by decide) hn e₅ he₅
      have hp (j : Fin 3) : ((ofThree (SmallBlocks.Five.configuration K)).common 0).planes j =
          fivePlane K j := fiveConfiguration_planes K j
      have hEq : fixedTemplateAt K (k+2) 2 .cone true .five =
          (ofThree (SmallBlocks.Five.configuration K)).template (k+2) 2 .cone true := by
        simp [fixedTemplateAt]
      change OrbitRelated (V := Coord K (k+2+2))
        (⨆ j, wedgePiece ((fivePlane K j).map e₅).dualAnnihilator (k+1))
        (fixedTemplateAt K (k+2) 2 .cone true .five)
      rw [hEq]
      simp only [hp] at h
      exact h
    · have h := packed_cone_orbit (ofThree (SmallBlocks.Two.configuration K))
        (by omega) (by decide) hn e₂ he₂
      have hp (j : Fin 4) : ((ofThree (SmallBlocks.Two.configuration K)).common 0).planes j =
          twoPlane K j := twoConfiguration_planes K j
      change OrbitRelated (V := Coord K (k+2+2))
        (⨆ j, wedgePiece ((twoPlane K j).map e₂).dualAnnihilator (k+1))
        ((ofThree (SmallBlocks.Two.configuration K)).template (k+2) 2 .cone true)
      simp only [hp] at h
      exact h
  have w' := wf.transport_retemplate e (fun z => (models z).symm)
  refine ⟨ps,hps,hv,hs,?_⟩
  let T := min (capacity (k+2) 2) (nominal ⟨k+2,2,a,b,bs,.cone,true,off⟩ ps)
  have w'' : MixedOrbitWitness (k+1) a b T
      (fun z : G => fixedTemplateAt K (k+2) 2 .cone true (bs.get (f z).1).block) := by
    obtain ⟨t,c,g,ht,hc,hr⟩ := w'
    exact ⟨t,c,g,ht,hc,(min_le_left ..).trans hr⟩
  apply mixedWitness_extend_slots f ?_ w''
  intro z
  exact ⟨LinearEquiv.refl K _, by simp [changeDegree]⟩

end
end BDD.GeneralDegree
