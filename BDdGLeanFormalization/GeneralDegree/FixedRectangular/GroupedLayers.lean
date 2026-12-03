module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.FourGraph
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.GroupedSquare
import Mathlib.Tactic

/-! Two-layer graph fillings with FOUR pairs in designated ordinary graph slots. -/

open Module exteriorPower ThreePlane ExteriorSquare

namespace BDD.GeneralDegree.FixedRectangular

open SmallBlocks

@[expose] public section

variable {K H V : Type*} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

noncomputable def fourSquare (f : ((Fin 4 → K) × K) →ₗ[K] H) :
    Submodule K (⋀[K]^2 H) :=
  ⨆ i, powerPiece ((Four.squarePlanes K i).map f) 2

structure SquareFamily4 (K H : Type*) [Field K] [AddCommGroup H] [Module K H]
    (b w u v : ℕ) extends SquareFamily K H b u v where
  four : Fin w → ((Fin 4 → K) × K) →ₗ[K] H

namespace SquareFamily4

variable {b w u v : ℕ}

noncomputable def space (F : SquareFamily4 K H b w u v) : Submodule K (⋀[K]^2 H) :=
  F.toSquareFamily.space ⊔ ⨆ i, fourSquare (F.four i)

def map (F : SquareFamily4 K H b w u v) (e : H →ₗ[K] V) (he : Function.Injective e) :
    SquareFamily4 K V b w u v :=
  ⟨F.toSquareFamily.map e he, fun i => e.comp (F.four i)⟩

theorem space_map (F : SquareFamily4 K H b w u v) (e : H →ₗ[K] V) (he : Function.Injective e) :
    (F.map e he).space = F.space.map (exteriorPower.map 2 e) := by
  simp only [space,map,SquareFamily.space_map,Submodule.map_sup,Submodule.map_iSup,
    fourSquare,powerPiece_map_linear,Submodule.map_comp]

def append {b' w' u' v' : ℕ} (F : SquareFamily4 K H b w u v) (G : SquareFamily4 K H b' w' u' v') :
    SquareFamily4 K H (b+b') (w+w') (u+u') (v+v') :=
  ⟨F.toSquareFamily.append G.toSquareFamily, Sum.elim F.four G.four ∘ finSumFinEquiv.symm⟩

theorem space_append {b' w' u' v' : ℕ} (F : SquareFamily4 K H b w u v) (G : SquareFamily4 K H b' w' u' v') :
    (F.append G).space = F.space ⊔ G.space := by
  simp only [space,append,SquareFamily.space_append,Function.comp_apply]
  let f (i : Fin (w+w')) := fourSquare (Sum.elim F.four G.four (finSumFinEquiv.symm i))
  have hj : (⨆ i, f i) = (⨆ i, fourSquare (F.four i)) ⊔ ⨆ i, fourSquare (G.four i) := by
    rw [← finSumFinEquiv.surjective.iSup_comp f]
    simp [f, iSup_sum]
  change (F.toSquareFamily.space ⊔ G.toSquareFamily.space) ⊔ (⨆ i, f i) =
    (F.toSquareFamily.space ⊔ ⨆ i, fourSquare (F.four i)) ⊔
      (G.toSquareFamily.space ⊔ ⨆ j, fourSquare (G.four j))
  rw [hj]
  exact sup_sup_sup_comm _ _ _ _

theorem ordinary_filling [FiniteDimensional K H] {n : ℕ} (hd : finrank K H = n)
    (hn : 5 ≤ n) (hb : 3*b = n.choose 2) :
    ∃ F : SquareFamily4 K H b 0 0 0, F.space = ⊤ := by
  obtain ⟨A,hA⟩ := SquareFamily.ordinary_filling hd hn hb
  exact ⟨⟨A,Fin.elim0⟩, by simp [space,hA]⟩

end SquareFamily4

/-- The first old coordinates are paired up, with the remaining coordinates
reserved for the genuine ordinary graph slots. -/
def pairIndex (w z : ℕ) : ((Fin w × Fin 2) ⊕ Fin z) ≃ Fin (2*w+z) :=
  (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm w 2))) (Equiv.refl _)).trans
    finSumFinEquiv

def pairArray {w z : ℕ} (U : Fin z → Fin z → Triple K) :
    Fin (2*w+z) → Fin (2*w+z) → Triple K :=
  fun i j => sumArray (repeatArray (blockTwo (K := K))) U
    ((pairIndex w z).symm i) ((pairIndex w z).symm j)

theorem pairArray_kernel {w z : ℕ} {U : Fin z → Fin z → Triple K}
    (hU : ∀ x, contractionSum U x = 0 → x = 0) :
    ∀ x, contractionSum (pairArray (w := w) U) x = 0 → x = 0 := by
  intro v hv
  let e := pairIndex w z
  let A : ((Fin w × Fin 2) ⊕ Fin z) → ((Fin w × Fin 2) ⊕ Fin z) → Triple K :=
    sumArray (repeatArray blockTwo) U
  have hh : contractionSum A (v ∘ e) = 0 := by
    funext i t
    have he := congrFun (congrFun hv (e i)) t
    change (∑ j, contraction (A (e.symm (e i)) (e.symm j)) (v j) t) = 0 at he
    rw [Equiv.symm_apply_apply, ← e.sum_comp] at he
    simpa [contractionSum] using he
  have he := sumArray_kernel (repeatArray_kernel blockTwo_kernel) hU _ hh
  funext j
  simpa [e] using congrFun he (e.symm j)

def fourLabel {w u v z : ℕ} (a : Fin w) : Fin 2 ↪ LayerIndex u v (2*w+z) :=
  ⟨fun i => .inr (pairIndex w z (.inl (a,i))), by
    intro i j h
    exact (Prod.mk.inj ((Sum.inl.inj ((pairIndex w z).injective (Sum.inr.inj h))))).2⟩

theorem four_layer_planes {w u v z : ℕ} (U : Fin z → Fin z → Triple K) (a : Fin w) (i : Fin 2) :
    (Four.squarePlanes K i).map
        ((graphEmbed K (fourLabel (u := u) (v := v) (z := z) a)).comp (Four.graphLinear K)) =
      (graphMap (layerArray (pairArray U)) (fourLabel a i)).range := by
  rw [Submodule.map_comp,Four.squarePlanes_map_graphLinear,← LinearMap.range_comp]
  congr 1
  apply graphEmbed_comp
  · intro j
    simp [layerArray,sumArray,repeatArray,pairArray,fourLabel]
  · intro j hj
    rcases j with j|j
    · rfl
    · obtain ⟨x,rfl⟩ := (pairIndex w z).surjective j
      rcases x with ⟨b,t⟩|t
      · have hb : b ≠ a := by
          intro he
          subst b
          exact hj ⟨t,rfl⟩
        simp [layerArray,sumArray,repeatArray,pairArray,fourLabel,hb]
      · simp [layerArray,sumArray,pairArray,fourLabel]

/-- Reclassify the paired slots of the existing graph family as whole FOUR blocks. -/
noncomputable def groupedLayer {w u v z : ℕ} (U : Fin z → Fin z → Triple K) :
    SquareFamily4 K (Space K (LayerIndex u v (2*w+z))) (z+1) w u v where
  ordinary := Fin.lastCases ((graphFamily (pairArray U)).ordinary (Fin.last (2*w+z)))
    (fun j => (graphFamily (pairArray U)).ordinary (pairIndex w z (.inr j)).castSucc)
  five := (graphFamily (pairArray U)).five
  two := (graphFamily (pairArray U)).two
  four := fun i => (graphEmbed K (fourLabel i)).comp (Four.graphLinear K)

private theorem castAdd_one {n : ℕ} (i : Fin n) : i.castAdd 1 = i.castSucc := rfl

private theorem natAdd_zero_last (n : ℕ) : Fin.natAdd n (0 : Fin 1) = Fin.last n :=
  Fin.ext (by simp)

set_option maxHeartbeats 1200000 in
theorem groupedLayer_space {w u v z : ℕ} (U : Fin z → Fin z → Triple K) :
    (groupedLayer U (w := w) (u := u) (v := v)).space =
      (graphFamily (pairArray U) (z := 2*w+z) (u := u) (v := v)).space := by
  let G := graphFamily (pairArray U) (z := 2*w+z) (u := u) (v := v)
  let P (i : Fin (2*w+z+1)) := powerPiece (G.ordinary i).val 2
  have e₁ : (⨆ i : Fin (z+1), powerPiece ((groupedLayer U (w := w) (u := u) (v := v)).ordinary i).val 2) =
      P (Fin.last (2*w+z)) ⊔ (⨆ j : Fin z, P (pairIndex w z (.inr j)).castSucc) := by
    rw [← (finSumFinEquiv (m := z) (n := 1)).surjective.iSup_comp]
    simp only [iSup_sum]
    rw [sup_comm]
    congr 1 <;> simp [groupedLayer,P,G,finSumFinEquiv,castAdd_one,natAdd_zero_last]
  have e₂ : (⨆ i, fourSquare ((groupedLayer U (w := w) (u := u) (v := v)).four i)) =
      ⨆ a : Fin w, ⨆ i : Fin 2, P (pairIndex w z (.inl (a,i))).castSucc := by
    simp only [groupedLayer,fourSquare]
    exact iSup_congr fun a => iSup_congr fun i => by
      rw [four_layer_planes U]
      simp [P,G,graphFamily,fourLabel]
  have e₃ : (⨆ i, P i) =
      P (Fin.last (2*w+z)) ⊔
      (⨆ j : Fin z, P (pairIndex w z (.inr j)).castSucc) ⊔
      ⨆ a : Fin w, ⨆ i : Fin 2, P (pairIndex w z (.inl (a,i))).castSucc := by
    rw [← (finSumFinEquiv (m := 2*w+z) (n := 1)).surjective.iSup_comp]
    simp only [iSup_sum]
    have eq₁ : (⨆ i : Fin 1, P (finSumFinEquiv (.inr i))) = P (Fin.last (2*w+z)) := by
      simp [finSumFinEquiv,natAdd_zero_last]
    have eq₂ : (⨆ i : Fin (2*w+z), P (finSumFinEquiv (.inl i))) =
        (⨆ a : Fin w, ⨆ i : Fin 2, P (pairIndex w z (.inl (a,i))).castSucc) ⊔
          ⨆ j : Fin z, P (pairIndex w z (.inr j)).castSucc := by
      rw [← (pairIndex w z).surjective.iSup_comp]
      simp [finSumFinEquiv, iSup_sum, iSup_prod, castAdd_one]
    rw [eq₁,eq₂]
    ac_rfl
  change SquareFamily4.space (groupedLayer U) = G.space
  unfold SquareFamily4.space SquareFamily.space
  rw [e₁,e₂]
  change (((_ ⊔ _) ⊔ (⨆ i, fiveSquare (G.five i))) ⊔ (⨆ i, twoSquare (G.two i))) ⊔ _ =
    (((⨆ i, P i) ⊔ (⨆ i, fiveSquare (G.five i))) ⊔ (⨆ i, twoSquare (G.two i)))
  rw [e₃]
  ac_rfl

/-- The proved graph-layer filling applies after designating any number of
FOUR pairs in the unmarked part of its input array. -/
theorem extend_squareFamily4 [FiniteDimensional K H] {b w₀ u₀ v₀ w u v z : ℕ}
    (F : SquareFamily4 K H b w₀ u₀ v₀) (hf : F.space = ⊤)
    (hm : finrank K H = 3*u+4*v+(2*w+z)) (hz : 2 ≤ z) :
    ∃ G : SquareFamily4 K (Space K (LayerIndex u v (2*w+z))) (b+(z+1)) (w₀+w) (u₀+u) (v₀+v),
      G.space = ⊤ := by
  obtain ⟨U,hU⟩ := hasBlocks_fin (K := K) z hz
  let I := LayerIndex u v (2*w+z)
  let e : H ≃ₗ[K] (I → K) := LinearEquiv.ofFinrankEq _ _ (by rw [hm,Module.finrank_pi,layerIndex_card])
  let f := (LinearMap.inl K (I → K) (Triple K)).comp e.toLinearMap
  let F' := F.map f (LinearMap.inl_injective.comp e.injective)
  refine ⟨F'.append (groupedLayer U),?_⟩
  rw [SquareFamily4.space_append, SquareFamily4.space_map, hf, Submodule.map_top,
    groupedLayer_space, graphFamily_space, ← sup_assoc]
  have he : (exteriorPower.map 2 f).range = oldPower (K := K) (I := I) := by
    dsimp only [f,oldPower]
    rw [exteriorPower.map_comp,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (exteriorPower.map_surjective e.surjective),Submodule.map_top]
  rw [he]
  exact layer_fills (pairArray_kernel hU)


private theorem layerSpace_finrank (K : Type*) [Field K] (w u v z : ℕ) :
    finrank K (Space K (LayerIndex u v (2*w+z))) = 3*u+4*v+(2*w+z)+3 := by
  rw [Module.finrank_prod, Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,layerIndex_card]

/-- The two layer loads, with the allocated counts tied to their labels. -/
structure Packed4 (n w u v : ℕ) where
  fourFirst : ℕ
  fiveFirst : ℕ
  twoFirst : ℕ
  four_le : fourFirst ≤ w
  five_le : fiveFirst ≤ u
  two_le : twoFirst ≤ v
  dimension : 11 ≤ n
  first : 2*fourFirst+3*fiveFirst+4*twoFirst+8 ≤ n
  second : 2*(w-fourFirst)+3*(u-fiveFirst)+4*(v-twoFirst)+5 ≤ n

/-- The two genuine graph layers construct an exterior-square filling at the
checked counts, with one linear map per whole marked seed tuple. -/
theorem packed_squareFamily4 [FiniteDimensional K H] {n b w u v : ℕ}
    (hH : finrank K H = n) (p : Packed4 n w u v)
    (hb : 3*(b+2*w+3*u+4*v) = n.choose 2) :
    ∃ F : SquareFamily4 K H b w u v, F.space = ⊤ := by
  let w₁ := p.fourFirst
  let w₂ := w-w₁
  let u₁ := p.fiveFirst
  let v₁ := p.twoFirst
  let u₂ := u-u₁
  let v₂ := v-v₁
  let z₁ := n-6-2*w₁-3*u₁-4*v₁
  let z₂ := n-3-2*w₂-3*u₂-4*v₂
  have h₁ : 3*u₁+4*v₁+(2*w₁+z₁)=n-6 := by
    dsimp [z₁,w₁,u₁,v₁]
    have := p.first
    omega
  have h₂ : 3*u₂+4*v₂+(2*w₂+z₂)=n-3 := by
    dsimp [z₂,w₂,w₁,u₂,v₂,u₁,v₁]
    have := p.second
    omega
  have hz₁ : 2 ≤ z₁ := by
    dsimp [z₁,w₁,u₁,v₁]
    have := p.first
    omega
  have hz₂ : 2 ≤ z₂ := by
    dsimp [z₂,w₂,w₁,u₂,v₂,u₁,v₁]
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
  obtain ⟨F₀,hF₀⟩ := SquareFamily4.ordinary_filling (K := K) (H := H₀) (finrank_coord _ _)
    (by omega : 5 ≤ n-6) hb₀
  obtain ⟨F₁,hF₁⟩ := extend_squareFamily4 F₀ hF₀ ((finrank_coord K _).trans h₁.symm) hz₁
  have hdim₁ : finrank K (Space K (LayerIndex u₁ v₁ (2*w₁+z₁))) = 3*u₂+4*v₂+(2*w₂+z₂) := by
    rw [layerSpace_finrank,h₁,h₂]
    omega
  obtain ⟨F₂,hF₂⟩ := extend_squareFamily4 F₁ hF₁ hdim₁ hz₂
  have hdim₂ : finrank K (Space K (LayerIndex u₂ v₂ (2*w₂+z₂))) = n := by
    rw [layerSpace_finrank,h₂]
    omega
  let e := LinearEquiv.ofFinrankEq (Space K (LayerIndex u₂ v₂ (2*w₂+z₂))) H (hdim₂.trans hH.symm)
  have hW : w₁+w₂=w := by dsimp [w₂,w₁]; have := p.four_le; omega
  have hU : u₁+u₂=u := by dsimp [u₂,u₁]; have := p.five_le; omega
  have hV : v₁+v₂=v := by dsimp [v₂,v₁]; have := p.two_le; omega
  have hB : b₀+(z₁+1)+(z₂+1)=b := by omega
  have hf : (F₂.map e.toLinearMap e.injective).space = ⊤ := by
    rw [SquareFamily4.space_map,hF₂,Submodule.map_top,
      LinearMap.range_eq_top.mpr (exteriorPower.map_surjective e.surjective)]
  have he : ∃ F : SquareFamily4 K H (b₀+(z₁+1)+(z₂+1)) (0+w₁+w₂) (0+u₁+u₂) (0+v₁+v₂), F.space=⊤ :=
    ⟨F₂.map e.toLinearMap e.injective,hf⟩
  have hpack : (b₀+(z₁+1)+(z₂+1),0+w₁+w₂,0+u₁+u₂,0+v₁+v₂) = (b,w,u,v) :=
    Prod.ext hB (Prod.ext (by simpa only [Nat.zero_add] using hW)
      (Prod.ext (by simpa only [Nat.zero_add] using hU) (by simpa only [Nat.zero_add] using hV)))
  exact (congrArg (fun p : ℕ × ℕ × ℕ × ℕ =>
    ∃ F : SquareFamily4 K H p.1 p.2.1 p.2.2.1 p.2.2.2, F.space = ⊤) hpack).mp he

end
end BDD.GeneralDegree.FixedRectangular
