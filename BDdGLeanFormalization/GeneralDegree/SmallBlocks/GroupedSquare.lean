module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.GraphMaps
import Mathlib.Tactic

/-! # Two layers of marked square fillings by genuine linear maps of seed tuples -/

open Module exteriorPower ThreePlane ExteriorSquare

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

variable {K H W : Type*} [Field K] [AddCommGroup H] [Module K H]
    [AddCommGroup W] [Module K W]

noncomputable def fiveSquare (f : (Fin 7 → K) →ₗ[K] H) :
    Submodule K (⋀[K]^2 H) :=
  ⨆ i, powerPiece ((fivePlane K i).map f) 2

noncomputable def twoSquare (f : (Fin 9 → K) →ₗ[K] H) :
    Submodule K (⋀[K]^2 H) :=
  ⨆ i, powerPiece ((twoPlane K i).map f) 2

/-- Marks describe one map of the whole seed, retaining all its plane incidences. -/
structure SquareFamily (K H : Type*) [Field K] [AddCommGroup H] [Module K H] (b u v : ℕ) where
  ordinary : Fin b → Plane K H
  five : Fin u → (Fin 7 → K) →ₗ[K] H
  two : Fin v → (Fin 9 → K) →ₗ[K] H

namespace SquareFamily

variable {b u v : ℕ}

noncomputable def space (F : SquareFamily K H b u v) : Submodule K (⋀[K]^2 H) :=
  ((⨆ i, powerPiece (F.ordinary i).val 2) ⊔ ⨆ i, fiveSquare (F.five i)) ⊔ ⨆ i, twoSquare (F.two i)

def map (F : SquareFamily K H b u v) (e : H →ₗ[K] W) (he : Function.Injective e) :
    SquareFamily K W b u v where
  ordinary := fun i => mapPlane e he (F.ordinary i)
  five := fun i => e.comp (F.five i)
  two := fun i => e.comp (F.two i)

theorem space_map (F : SquareFamily K H b u v) (e : H →ₗ[K] W) (he : Function.Injective e) :
    (F.map e he).space = F.space.map (exteriorPower.map 2 e) := by
  simp only [space,map,Submodule.map_sup,Submodule.map_iSup,fiveSquare,twoSquare,
    powerPiece_map_linear,Submodule.map_comp]
  rfl

def append {b' u' v' : ℕ} (F : SquareFamily K H b u v) (G : SquareFamily K H b' u' v') :
    SquareFamily K H (b+b') (u+u') (v+v') where
  ordinary := Sum.elim F.ordinary G.ordinary ∘ finSumFinEquiv.symm
  five := Sum.elim F.five G.five ∘ finSumFinEquiv.symm
  two := Sum.elim F.two G.two ∘ finSumFinEquiv.symm

private theorem iSup_append_fin {s t : ℕ} {A : Type*} {B : Type*} [CompleteLattice B]
    (f : Fin s → A) (g : Fin t → A) (p : A → B) :
    (⨆ i : Fin (s+t), p (Sum.elim f g (finSumFinEquiv.symm i))) =
      (⨆ i, p (f i)) ⊔ ⨆ j, p (g j) := by
  let h (i : Fin (s+t)) := p (Sum.elim f g (finSumFinEquiv.symm i))
  calc
    (⨆ i, h i) = ⨆ j : Fin s ⊕ Fin t, h (finSumFinEquiv j) :=
      (finSumFinEquiv.surjective.iSup_comp h).symm
    _ = _ := by simp only [h,Equiv.symm_apply_apply,iSup_sum,Sum.elim_inl,Sum.elim_inr]

theorem space_append {b' u' v' : ℕ} (F : SquareFamily K H b u v) (G : SquareFamily K H b' u' v') :
    (F.append G).space = F.space ⊔ G.space := by
  simp only [space,append,Function.comp_apply]
  rw [iSup_append_fin F.ordinary G.ordinary (fun P => powerPiece P.val 2),
    iSup_append_fin F.five G.five fiveSquare,iSup_append_fin F.two G.two twoSquare]
  ac_rfl

/-- The initial unmarked filling at a dimension with capacity divisible by three. -/
theorem ordinary_filling [FiniteDimensional K H] {n : ℕ} (hd : finrank K H = n)
    (hn : 5 ≤ n) (hb : 3*b = n.choose 2) :
    ∃ F : SquareFamily K H b 0 0, F.space = ⊤ := by
  obtain ⟨l,hlen,hr⟩ := (square_interpolation (K := K) (V := H) (show 3 ≤ finrank K H by omega) b).2
  have hr' : finrank K (spanPlanes l) = n.choose 2 := by
    simpa [hd,hb,show n ≠ 4 by omega] using hr
  let F : SquareFamily K H b 0 0 := ⟨fun i => l.get (i.cast hlen.symm),Fin.elim0,Fin.elim0⟩
  use F
  have hs : F.space = spanPlanes l := by
    rw [spanPlanes_eq_iSup]
    simp only [space,F,iSup_of_empty,sup_bot_eq]
    exact (finCongr hlen.symm).surjective.iSup_comp (fun j => powerPiece (l.get j).val 2)
  rw [hs]
  apply Submodule.eq_top_of_finrank_eq
  rwa [exteriorPower.finrank_eq,hd]

end SquareFamily

/-- The newly appended part consists of unmarked graph planes and the base plane,
together with whole marked tuples witnessed by the explicit graph maps. -/
noncomputable def graphFamily {u v z : ℕ} (U : Fin z → Fin z → Triple K) :
    SquareFamily K (Space K (LayerIndex u v z)) (z+1) u v where
  ordinary := fun j =>
    Fin.lastCases
      ⟨(LinearMap.inr K (LayerIndex u v z → K) (Triple K)).range, by
        rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective,Module.finrank_pi,Fintype.card_fin]⟩
      (fun i => ⟨(graphMap (layerArray U) (Sum.inr i)).range, by
        rw [LinearMap.finrank_range_of_inj (graphMap_injective _ _),Module.finrank_pi,Fintype.card_fin]⟩)
      j
  five := fun i => (graphEmbed K (fiveLabel i)).comp (fiveGraphMap K)
  two := fun i => (graphEmbed K (twoLabel i)).comp (twoGraphMap K)

set_option maxHeartbeats 650000 in
theorem graphFamily_space {u v z : ℕ} (U : Fin z → Fin z → Triple K) :
    (graphFamily U (u := u) (v := v)).space = basePower ⊔
      ⨆ i, powerPiece (graphMap (layerArray U) i).range 2 := by
  let G := graphFamily U (u := u) (v := v)
  let Q (i : LayerIndex u v z) := powerPiece (graphMap (layerArray U) i).range 2
  have hbase : powerPiece (G.ordinary (Fin.last z)).val 2 = basePower := by
    dsimp only [G,graphFamily]
    rw [Fin.lastCases_last,ThreePlane.powerPiece_range]
    rfl
  have hnew (i : Fin z) : powerPiece (G.ordinary i.castSucc).val 2 = Q (.inr i) := by
    dsimp only [G,graphFamily]
    rw [Fin.lastCases_castSucc]
  have hOrd : (⨆ i, powerPiece (G.ordinary i).val 2) =
      basePower ⊔ ⨆ i : Fin z, Q (.inr i) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hbase.le.trans le_sup_left
      · exact (hnew j).le.trans ((le_iSup (fun k => Q (.inr k)) j).trans le_sup_right)
    · apply sup_le
      · rw [← hbase]
        exact le_iSup (fun i => powerPiece (G.ordinary i).val 2) (Fin.last z)
      · exact iSup_le fun j => (hnew j).ge.trans (le_iSup (fun i => powerPiece (G.ordinary i).val 2) j.castSucc)
  have hf (a : Fin u) : fiveSquare (G.five a) = ⨆ i, Q (fiveLabel a i) := by
    unfold fiveSquare
    apply iSup_congr
    intro i
    exact congrArg (fun P => powerPiece P 2) (five_layer_planes K U a i)
  have ht (a : Fin v) : twoSquare (G.two a) = ⨆ i, Q (twoLabel a i) := by
    unfold twoSquare
    rw [← twoIndex.surjective.iSup_comp (fun i => Q (twoLabel a i))]
    apply iSup_congr
    intro i
    exact congrArg (fun P => powerPiece P 2) (two_layer_planes K U a i)
  change G.space = basePower ⊔ ⨆ i, Q i
  unfold SquareFamily.space
  rw [hOrd,iSup_congr hf,iSup_congr ht,iSup_sum,iSup_sum,iSup_prod,iSup_prod]
  change ((basePower ⊔ (⨆ i : Fin z, Q (.inr i))) ⊔ (⨆ a, ⨆ i, Q (.inl (.inl (a,i))))) ⊔
      (⨆ a, ⨆ i, Q (.inl (.inr (a,i)))) = _
  ac_rfl

/-- Append a prescribed layer to an already filled exterior square. -/
theorem extend_squareFamily [FiniteDimensional K H] {b u₀ v₀ u v z : ℕ}
    (F : SquareFamily K H b u₀ v₀) (hf : F.space = ⊤)
    (hm : finrank K H = 3*u+4*v+z) (hz : 2 ≤ z) :
    ∃ G : SquareFamily K (Space K (LayerIndex u v z)) (b+(z+1)) (u₀+u) (v₀+v),
      G.space = ⊤ := by
  obtain ⟨U,hU⟩ := hasBlocks_fin (K := K) z hz
  let I := LayerIndex u v z
  let e : H ≃ₗ[K] (I → K) := LinearEquiv.ofFinrankEq _ _ (by rw [hm,Module.finrank_pi,layerIndex_card])
  let f := (LinearMap.inl K (I → K) (Triple K)).comp e.toLinearMap
  let F' := F.map f (LinearMap.inl_injective.comp e.injective)
  refine ⟨F'.append (graphFamily U),?_⟩
  rw [SquareFamily.space_append, SquareFamily.space_map, hf, Submodule.map_top,
    graphFamily_space, ← sup_assoc]
  have he : (exteriorPower.map 2 f).range = oldPower (K := K) (I := I) := by
    dsimp only [f,oldPower]
    rw [exteriorPower.map_comp,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (exteriorPower.map_surjective e.surjective),Submodule.map_top]
  rw [he]
  exact layer_fills hU

private theorem layerSpace_finrank (K : Type*) [Field K] (u v z : ℕ) :
    finrank K (Space K (LayerIndex u v z)) = 3*u+4*v+z+3 := by
  rw [Module.finrank_prod, Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,layerIndex_card]

/-- The two genuine graph layers construct an exterior-square filling at the
checked counts, with one linear map per whole marked seed tuple. -/
theorem packed_squareFamily [FiniteDimensional K H] {n b u v : ℕ} {l : List ℕ}
    (hH : finrank K H = n) (p : Packed n u v l)
    (hb : 3*(b+3*u+4*v) = n.choose 2) :
    ∃ F : SquareFamily K H b u v, F.space = ⊤ := by
  let u₁ := p.fiveFirst
  let v₁ := p.twoFirst
  let u₂ := u-u₁
  let v₂ := v-v₁
  let z₁ := n-6-3*u₁-4*v₁
  let z₂ := n-3-3*u₂-4*v₂
  have h₁ : 3*u₁+4*v₁+z₁=n-6 := by
    dsimp [z₁,u₁,v₁]
    have := p.first
    omega
  have h₂ : 3*u₂+4*v₂+z₂=n-3 := by
    dsimp [z₂,u₂,v₂,u₁,v₁]
    have := p.second
    omega
  have hz₁ : 2 ≤ z₁ := by
    dsimp [z₁,u₁,v₁]
    have := p.first
    omega
  have hz₂ : 2 ≤ z₂ := by
    dsimp [z₂,u₂,v₂,u₁,v₁]
    have := p.second
    omega
  have hn := p.dimension
  have h₃ : (n-6).choose 2 + 3*((n-6)+1) + 3*((n-3)+1) = n.choose 2 := by
    have e₁ : n-6+3=n-3 := by omega
    have e₂ : n-3+3=n := by omega
    rw [← choose_add_three (n-6),e₁,← choose_add_three (n-3),e₂]
  let b₀ := (n-6).choose 2/3
  have hb₀ : 3*b₀ = (n-6).choose 2 := by dsimp [b₀]; omega
  let H₀ := Coord K (n-6)
  obtain ⟨F₀,hF₀⟩ := SquareFamily.ordinary_filling (K := K) (H := H₀) (finrank_coord _ _)
    (by omega : 5 ≤ n-6) hb₀
  obtain ⟨F₁,hF₁⟩ := extend_squareFamily F₀ hF₀ ((finrank_coord K _).trans h₁.symm) hz₁
  have hdim₁ : finrank K (Space K (LayerIndex u₁ v₁ z₁)) = 3*u₂+4*v₂+z₂ := by
    rw [layerSpace_finrank,h₁,h₂]
    omega
  obtain ⟨F₂,hF₂⟩ := extend_squareFamily F₁ hF₁ hdim₁ hz₂
  have hdim₂ : finrank K (Space K (LayerIndex u₂ v₂ z₂)) = n := by
    rw [layerSpace_finrank,h₂]
    omega
  let e := LinearEquiv.ofFinrankEq (Space K (LayerIndex u₂ v₂ z₂)) H (hdim₂.trans hH.symm)
  have hU : u₁+u₂=u := by dsimp [u₂,u₁]; have := p.five_le; omega
  have hV : v₁+v₂=v := by dsimp [v₂,v₁]; have := p.two_le; omega
  have hB : b₀+(z₁+1)+(z₂+1)=b := by omega
  have hf : (F₂.map e.toLinearMap e.injective).space = ⊤ := by
    rw [SquareFamily.space_map,hF₂,Submodule.map_top,
      LinearMap.range_eq_top.mpr (exteriorPower.map_surjective e.surjective)]
  have he : ∃ F : SquareFamily K H (b₀+(z₁+1)+(z₂+1)) (0+u₁+u₂) (0+v₁+v₂), F.space=⊤ :=
    ⟨F₂.map e.toLinearMap e.injective,hf⟩
  have hU' : 0+u₁+u₂=u := by simpa only [Nat.zero_add] using hU
  have hV' : 0+v₁+v₂=v := by simpa only [Nat.zero_add] using hV
  have hp : (b₀+(z₁+1)+(z₂+1),0+u₁+u₂,0+v₁+v₂) = (b,u,v) :=
    Prod.ext hB (Prod.ext hU' hV')
  have heq := congrArg (fun p : ℕ × ℕ × ℕ => ∃ F : SquareFamily K H p.1 p.2.1 p.2.2, F.space = ⊤) hp
  exact heq.mp he

end
end BDD.GeneralDegree.SmallBlocks
