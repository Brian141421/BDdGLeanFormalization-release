module

public import BDdGLeanFormalization.ThreePlaneExtension
public import BDdGLeanFormalization.ExteriorIncidence
import Mathlib.Data.Fintype.Powerset

/-! # Exterior-square witnesses for three-planes -/

open Module Set exteriorPower Set.powersetCard

namespace ExteriorSquare

@[expose] public section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Plane (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {U : Submodule K V // finrank K U = 3}

/-- The exterior span of a list of three-planes. -/
noncomputable def spanPlanes : List (Plane K V) → Submodule K (⋀[K]^2 V)
  | [] => ⊥
  | U :: us => powerPiece U.val 2 ⊔ spanPlanes us

theorem spanPlanes_append (us ws : List (Plane K V)) :
    spanPlanes (us ++ ws) = spanPlanes us ⊔ spanPlanes ws := by
  induction us with
  | nil => simp [spanPlanes]
  | cons u us ih => simp only [List.cons_append, spanPlanes, ih, sup_assoc]

theorem spanPlanes_eq_iSup (l : List (Plane K V)) :
    spanPlanes l = ⨆ i : Fin l.length, powerPiece (l.get i).val 2 := by
  induction l with
  | nil => simp [spanPlanes]
  | cons u us ih =>
    rw [spanPlanes, ih]
    apply le_antisymm
    · apply sup_le
      · exact le_iSup (fun i : Fin (u :: us).length => powerPiece ((u :: us).get i).val 2)
          ⟨0, by simp⟩
      · exact iSup_le fun i => le_iSup
          (fun i : Fin (u :: us).length => powerPiece ((u :: us).get i).val 2) i.succ
    · apply iSup_le
      intro i
      change Fin (us.length+1) at i
      refine Fin.cases le_sup_left (fun j => ?_) i
      exact (le_iSup (fun i : Fin us.length => powerPiece (us.get i).val 2) j).trans le_sup_right

theorem spanPlanes_ofFn {r : ℕ} (w : Fin r → Plane K V) :
    spanPlanes (List.ofFn w) = ⨆ i, powerPiece (w i).val 2 := by
  rw [spanPlanes_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [List.get_ofFn]
    exact le_iSup (fun j => powerPiece (w j).val 2) ⟨i.val, by simpa using i.isLt⟩
  · exact iSup_le fun i => by
      simpa using le_iSup (fun j : Fin (List.ofFn w).length =>
        powerPiece ((List.ofFn w).get j).val 2) (Fin.cast List.length_ofFn.symm i)

private theorem finrank_sup_le_add {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (A B : Submodule K E) : finrank K ↥(A ⊔ B) ≤ finrank K A + finrank K B := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

theorem rank_le_nominal [FiniteDimensional K V] (l : List (Plane K V)) :
    finrank K (spanPlanes l) ≤ 3*l.length := by
  induction l with
  | nil => rw [spanPlanes, finrank_bot]; rfl
  | cons u us ih =>
    rw [spanPlanes, List.length_cons, mul_add, mul_one]
    have hu := finrank_cofactor u.val (q := 2) u.property
    have he := finrank_sup_le_add (powerPiece u.val 2) (spanPlanes us)
    rw [hu] at he
    omega

theorem rank_le_ambient [FiniteDimensional K V] (l : List (Plane K V)) :
    finrank K (spanPlanes l) ≤ (finrank K V).choose 2 := by
  rw [← exteriorPower.finrank_eq]
  exact Submodule.finrank_le _

/-- Transport a graph or coordinate witness along an injective linear map. -/
def mapPlane {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (U : Plane K V) : Plane K W :=
  ⟨U.val.map f, (Submodule.equivMapOfInjective f hf U.val).finrank_eq.symm.trans U.property⟩

theorem powerPiece_map_linear {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (U : Submodule K V) (q : ℕ) :
    (powerPiece U q).map (exteriorPower.map q f) = powerPiece (U.map f) q := by
  rw [powerPiece_eq_range, ← LinearMap.range_comp, ← exteriorPower.map_comp,
    ← ThreePlane.powerPiece_range, LinearMap.range_comp, Submodule.range_subtype]

theorem spanPlanes_map {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (l : List (Plane K V)) :
    spanPlanes (l.map (mapPlane f hf)) = (spanPlanes l).map (exteriorPower.map 2 f) := by
  induction l with
  | nil => simp [spanPlanes]
  | cons u us ih =>
    simp only [List.map_cons, spanPlanes, Submodule.map_sup, powerPiece_map_linear, ih]
    rfl

theorem finrank_spanPlanes_map {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (l : List (Plane K V)) :
    finrank K (spanPlanes (l.map (mapPlane f hf))) = finrank K (spanPlanes l) := by
  rw [spanPlanes_map]
  exact (Submodule.equivMapOfInjective _ (map_injective_field hf) _).finrank_eq.symm

/-- A full nominal-rank list has full nominal rank in each shorter prefix. -/
theorem rank_take_eq [FiniteDimensional K V] (l : List (Plane K V))
    (hl : finrank K (spanPlanes l) = 3*l.length) {r : ℕ} (hr : r ≤ l.length) :
    finrank K (spanPlanes (l.take r)) = 3*r := by
  have h₀ := rank_le_nominal (l.take r)
  rw [List.length_take, min_eq_left hr] at h₀
  have h₁ := rank_le_nominal (l.drop r)
  rw [List.length_drop, mul_tsub] at h₁
  have h₂ := finrank_sup_le_add (spanPlanes (l.take r)) (spanPlanes (l.drop r))
  rw [← spanPlanes_append, List.take_append_drop, hl] at h₂
  have h₃ : 3*r ≤ 3*l.length := Nat.mul_le_mul_left _ hr
  omega

/-- Appending any list preserves a filling rank. -/
theorem rank_append_eq_of_filling [FiniteDimensional K V] (l ws : List (Plane K V))
    (hl : finrank K (spanPlanes l) = (finrank K V).choose 2) :
    finrank K (spanPlanes (l ++ ws)) = (finrank K V).choose 2 := by
  apply (rank_le_ambient _).antisymm
  rw [← hl, spanPlanes_append]
  exact Submodule.finrank_mono le_sup_left

abbrev Coord (K : Type*) (n : ℕ) := Fin n → K

noncomputable def coordinatePlane {n : ℕ} (s : Finset (Fin n)) (hs : s.card = 3) :
    Plane K (Coord K n) :=
  ⟨coordinateSpan (Pi.basisFun K (Fin n)) (s : Set (Fin n)),
    (finrank_coordinateSpan_finset _ _).trans hs⟩

/-- A list of coordinate planes fills if every pair of basis indices occurs in a support. -/
theorem coordinate_filling {n : ℕ} (sets : List (Finset (Fin n)))
    (hcard : ∀ s ∈ sets, s.card = 3)
    (hcover : ∀ i j : Fin n, i ≠ j → ∃ s ∈ sets, i ∈ s ∧ j ∈ s) :
    spanPlanes (sets.attach.map (fun s => coordinatePlane (K := K) s.val (hcard _ s.prop))) = ⊤ := by
  classical
  let b := (Pi.basisFun K (Fin n)).exteriorPower 2
  let l := sets.attach.map (fun s => coordinatePlane (K := K) s.val (hcard _ s.prop))
  apply eq_top_iff.mpr
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  obtain ⟨i,j,hij,hs⟩ := Finset.card_eq_two.mp s.property
  obtain ⟨t, ht, hi, hj⟩ := hcover i j hij
  have ht' : coordinatePlane (K := K) t (hcard t ht) ∈ l := List.mem_map.mpr
    ⟨⟨t,ht⟩, List.mem_attach _ _, rfl⟩
  obtain ⟨a, ha, he⟩ := List.mem_iff_getElem.mp ht'
  rw [spanPlanes_eq_iSup]
  have H : powerPiece (coordinatePlane (K := K) t (hcard t ht)).val 2 ≤
      ⨆ i : Fin l.length, powerPiece (l.get i).val 2 := by
    rw [← he]
    exact le_iSup (fun i : Fin l.length => powerPiece (l.get i).val 2) ⟨a,ha⟩
  apply H
  rw [coordinatePlane, powerPiece_coordinateSpan]
  apply basis_mem_coordinateSpan
  change (↑s.val : Set (Fin n)) ⊆ (t : Set (Fin n))
  rw [hs]
  rw [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hi,hj⟩

theorem finrank_coord (K : Type*) [Field K] (n : ℕ) : finrank K (Coord K n) = n := by
  simp [Coord]

/-- A lower bound realized by a list of the specified length. -/
def Realizes (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (r d : ℕ) : Prop :=
  ∃ l : List (Plane K V), l.length = r ∧ d ≤ finrank K (spanPlanes l)

theorem Realizes.map {W : Type*} [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (hf : Function.Injective f) {r d : ℕ} (hs : Realizes K V r d) : Realizes K W r d := by
  obtain ⟨l, hl, hd⟩ := hs
  exact ⟨l.map (mapPlane f hf), by simpa using hl,
    (finrank_spanPlanes_map f hf l).symm ▸ hd⟩

theorem Realizes.of_finrank_eq {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (h : finrank K W = finrank K V)
    {r d : ℕ} (hs : Realizes K V r d) : Realizes K W r d := by
  let e := (finBasis K V).equivFun.trans (finBasisOfFinrankEq K W h).equivFun.symm
  exact hs.map e.toLinearMap e.injective

def Critical (K : Type*) [Field K] (n : ℕ) : Prop :=
  Realizes K (Coord K n) (n.choose 2/3) (3*(n.choose 2/3)) ∧
    Realizes K (Coord K n) ((n.choose 2+2)/3) (n.choose 2)

section Graphs

open ThreePlane

variable {a : ℕ}

noncomputable def basePlane : Plane K (Space K (Fin a)) :=
  ⟨(LinearMap.inr K (Coord K a) (Triple K)).range, by
    rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_pi,
      Fintype.card_fin]⟩

noncomputable def graphPlanes (u : Fin a → Fin a → Triple K) :
    List (Plane K (Space K (Fin a))) :=
  basePlane :: List.ofFn fun i =>
    ⟨(graphMap u i).range, by
      rw [LinearMap.finrank_range_of_inj (graphMap_injective u i), Module.finrank_pi,
        Fintype.card_fin]⟩

theorem span_graphPlanes (u : Fin a → Fin a → Triple K) :
    spanPlanes (graphPlanes u) = basePower ⊔ ⨆ i, powerPiece (graphMap u i).range 2 := by
  rw [graphPlanes, spanPlanes, spanPlanes_ofFn]
  change powerPiece (LinearMap.inr K (Coord K a) (Triple K)).range 2 ⊔ _ = _
  rw [powerPiece_range]
  rfl

theorem finrank_graphSpace (K : Type*) [Field K] (a : ℕ) :
    finrank K (Space K (Fin a)) = a+3 := by
  rw [Module.finrank_prod]
  simp

theorem choose_add_three (a : ℕ) : (a+3).choose 2 = a.choose 2 + 3*(a+1) := by
  rw [show a+3=a+2+1 by omega, Nat.choose_succ_succ' (a+2) 1,
    show a+2=a+1+1 by omega, Nat.choose_succ_succ' (a+1) 1,
    Nat.choose_succ_succ' a 1]
  simp
  omega

/-- The mixed and base components in the graph-extension quotient. -/
noncomputable def splitDetector :
    (⋀[K]^2 (Space K (Fin a))) →ₗ[K] ((Fin a → Triple K) × (⋀[K]^2 (Triple K))) :=
  crossDetector.prod (map 2 (LinearMap.snd K (Coord K a) (Triple K)))

theorem splitDetector_graph (u : Fin a → Fin a → Triple K) (i : Fin a) (v : Fin 2 → Triple K) :
    splitDetector (ιMulti K 2 (graphMap u i ∘ v)) =
      ((fun j t => (graphMap u i (v 0)).1 j * v 1 t - (graphMap u i (v 1)).1 j * v 0 t),
        ιMulti K 2 v) := by
  apply Prod.ext
  · funext j t
    exact crossDetector_apply (graphMap u i ∘ v) j t
  · change map 2 (LinearMap.snd K (Coord K a) (Triple K))
      (ιMulti K 2 (graphMap u i ∘ v)) = ιMulti K 2 v
    rw [map_apply_ιMulti]
    rfl

theorem splitDetector_surjective (ha : 2 ≤ a) : Function.Surjective (splitDetector (K := K) (a := a)) := by
  obtain ⟨u, hu⟩ := hasBlocks_fin (K := K) a ha
  rintro ⟨m, z⟩
  obtain ⟨x,hx⟩ := crossDetector_surjective u hu m
  let p := map 2 (LinearMap.snd K (Coord K a) (Triple K))
  let j := map 2 (LinearMap.inr K (Coord K a) (Triple K))
  have hp : p.comp j = LinearMap.id := by
    rw [show p = _ from rfl, show j = _ from rfl, ← map_comp, LinearMap.snd_comp_inr, map_id]
  refine ⟨x+j (z-p x), Prod.ext ?_ ?_⟩
  · change crossDetector (x+j (z-p x)) = m
    have hj : crossDetector (j (z-p x)) = 0 :=
      LinearMap.mem_ker.mp (basePower_le_ker (LinearMap.mem_range_self j _))
    rw [map_add,hx,hj,add_zero]
  · change p (x+j (z-p x)) = z
    rw [map_add, show p (j (z-p x)) = z-p x from LinearMap.congr_fun hp _, add_sub_cancel]

theorem splitDetector_ker (ha : 2 ≤ a) :
    (splitDetector (K := K) (a := a)).ker = oldPower := by
  let f := splitDetector (K := K) (a := a)
  let O : Submodule K (⋀[K]^2 (Space K (Fin a))) := oldPower
  have hle : O ≤ f.ker := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · exact LinearMap.mem_ker.mp (oldPower_le_ker (LinearMap.mem_range_self _ _))
    · change (map 2 (LinearMap.snd K (Coord K a) (Triple K))).comp
        (map 2 (LinearMap.inl K (Coord K a) (Triple K))) x = 0
      have he : (LinearMap.snd K (Coord K a) (Triple K)).comp
          (LinearMap.inl K (Coord K a) (Triple K)) = 0 := by ext; rfl
      rw [← map_comp, he]
      have hz : map 2 (0 : Coord K a →ₗ[K] Triple K) = 0 := by
        ext v
        simp
      rw [hz, LinearMap.zero_apply]
  have hV : finrank K (⋀[K]^2 (Space K (Fin a))) = a.choose 2 + 3*(a+1) := by
    rw [exteriorPower.finrank_eq, finrank_graphSpace, choose_add_three]
  have hO : finrank K O = a.choose 2 := by
    rw [show O = oldPower from rfl, oldPower,
      LinearMap.finrank_range_of_inj (map_injective_field LinearMap.inl_injective),
      exteriorPower.finrank_eq, finrank_coord]
  have hR : finrank K ((Fin a → Triple K) × (⋀[K]^2 (Triple K))) = 3*(a+1) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, exteriorPower.finrank_eq,
      show finrank K (Triple K) = 3 from finrank_coord K 3,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (3 : ℕ).choose 2 = 3 by decide]
    change a*3+3 = 3*(a+1)
    omega
  have hd := f.finrank_range_add_finrank_ker
  have ht : f.range = ⊤ := LinearMap.range_eq_top.mpr (splitDetector_surjective ha)
  rw [ht, finrank_top, hV, hR] at hd
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Exterior-square quotient coordinates, with the mixed component expressed
in the chosen basis of the old summand. -/
noncomputable def graphQuotientCoordinates (ha : 2 ≤ a) :
    ((⋀[K]^2 (Space K (Fin a))) ⧸ (oldPower (K := K) (I := Fin a))) ≃ₗ[K]
      ((Fin a → Triple K) × (⋀[K]^2 (Triple K))) :=
  (splitDetector_ker (K := K) ha) ▸
    (splitDetector (K := K) (a := a)).quotKerEquivOfSurjective (splitDetector_surjective ha)

/-- The exterior spans of the base and graph planes map bijectively onto
the quotient by the old exterior square. Their nominal dimensions add. -/
theorem graph_extension_quotient (ha : 2 ≤ a) :
    ∃ u : Fin a → Fin a → Triple K,
      finrank K (spanPlanes (graphPlanes u)) = 3*(a+1) ∧
      Function.Bijective
        ((oldPower (K := K) (I := Fin a)).mkQ.comp (spanPlanes (graphPlanes u)).subtype) ∧
      ∀ S : Submodule K (⋀[K]^2 (Space K (Fin a))), S ≤ oldPower →
        finrank K ↥(S ⊔ spanPlanes (graphPlanes u)) = finrank K S + 3*(a+1) := by
  obtain ⟨u, hu⟩ := exists_graph_extension (K := K) a ha
  let O : Submodule K (⋀[K]^2 (Space K (Fin a))) := oldPower
  let G := spanPlanes (graphPlanes u)
  have hdimO : finrank K O = a.choose 2 := by
    rw [show O = oldPower from rfl, oldPower,
      LinearMap.finrank_range_of_inj (map_injective_field LinearMap.inl_injective),
      exteriorPower.finrank_eq, finrank_coord]
  have hdimV : finrank K (⋀[K]^2 (Space K (Fin a))) = a.choose 2+3*(a+1) := by
    rw [exteriorPower.finrank_eq, finrank_graphSpace, choose_add_three]
  have hr (S : Submodule K (⋀[K]^2 (Space K (Fin a)))) (hS : S ≤ O) :
      finrank K S + 3*(a+1) ≤ finrank K ↥(S ⊔ G) := by
    rw [show G = spanPlanes (graphPlanes u) from rfl, span_graphPlanes, ← sup_assoc]
    exact hu S hS
  have hcap : finrank K G ≤ 3*(a+1) := by
    simpa [G, graphPlanes] using rank_le_nominal (graphPlanes u)
  have hfull := hr O le_rfl
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq O G
  have hG : finrank K G = 3*(a+1) := by omega
  have hdis : Disjoint G O := by
    rw [disjoint_iff, inf_comm, ← Submodule.finrank_eq_zero]
    omega
  let f := O.mkQ.comp G.subtype
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    change O.mkQ x = O.mkQ y at hxy
    have hz : O.mkQ ((x : ⋀[K]^2 (Space K (Fin a))) - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hx' : (x : ⋀[K]^2 (Space K (Fin a))) - y ∈ O :=
      (O.ker_mkQ ▸ (LinearMap.mem_ker.mpr hz))
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hdis) _
      (G.sub_mem x.property y.property) hx')
  have htop : O ⊔ G = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    omega
  have hsurj : Function.Surjective f := by
    change Function.Surjective (O.mkQ.comp G.subtype)
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
    exact (O.map_mkQ_eq_top G).mpr htop
  refine ⟨u, hG, ⟨hf, hsurj⟩, fun S hS => le_antisymm ?_ (hr S hS)⟩
  exact (finrank_sup_le_add S G).trans_eq (congrArg (finrank K S + ·) hG)

theorem realizes_add_three {r d : ℕ} (ha : 2 ≤ a)
    (hs : Realizes K (Coord K a) r d) :
    Realizes K (Coord K (a+3)) (r+(a+1)) (d+3*(a+1)) := by
  obtain ⟨u,hu⟩ := exists_graph_extension (K := K) a ha
  obtain ⟨l, hl, hd⟩ := hs
  let f := LinearMap.inl K (Coord K a) (Triple K)
  let l' := l.map (mapPlane f LinearMap.inl_injective)
  have hh : spanPlanes l' ≤ oldPower := by
    rw [show l' = l.map (mapPlane f LinearMap.inl_injective) from rfl, spanPlanes_map]
    exact LinearMap.map_le_range
  refine Realizes.of_finrank_eq (by rw [finrank_coord, finrank_graphSpace]) ⟨l' ++ graphPlanes u, ?_, ?_⟩
  · simp [l', hl, graphPlanes]
  · rw [spanPlanes_append, span_graphPlanes, ← sup_assoc]
    have he := hu (spanPlanes l') hh
    have hf := finrank_spanPlanes_map f LinearMap.inl_injective l
    exact (Nat.add_le_add_right (hd.trans_eq hf.symm) _).trans he

theorem critical_add_three (ha : 2 ≤ a) (hs : Critical K a) :
    Critical K (a+3) := by
  obtain ⟨h₁,h₂⟩ := hs
  unfold Critical
  rw [choose_add_three]
  have he (x : ℕ) : (x+3*(a+1))/3 = x/3+(a+1) := Nat.add_mul_div_left _ _ (by decide)
  rw [he, show a.choose 2+3*(a+1)+2=a.choose 2+2+3*(a+1) by omega, he,
    mul_add]
  exact ⟨realizes_add_three ha h₁, realizes_add_three ha h₂⟩

end Graphs

private def fano : List (Finset (Fin 7)) :=
  [{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4,5}]

private theorem fano_card : ∀ s ∈ fano, (s : Finset (Fin 7)).card = 3 := by decide +kernel

private theorem fano_covers :
    ∀ i j : Fin 7, i ≠ j → ∃ s ∈ fano, i ∈ s ∧ j ∈ s := by decide +kernel

theorem critical_seven : Critical K 7 := by
  let l := fano.attach.map (fun s => coordinatePlane (K := K) s.val (fano_card _ s.prop))
  have h := coordinate_filling (K := K) fano fano_card fano_covers
  have hr : 21 ≤ finrank K (spanPlanes l) := by
    change 21 ≤ finrank K (spanPlanes (fano.attach.map _))
    rw [h, finrank_top, exteriorPower.finrank_eq, finrank_coord]
    decide
  exact ⟨⟨l, by simp [l, fano]; decide, hr⟩, ⟨l, by simp [l, fano]; decide, hr⟩⟩

private def sole₃ : List (Finset (Fin 3)) := [{0,1,2}]
private theorem sole₃_card : ∀ s ∈ sole₃, (s : Finset (Fin 3)).card = 3 := by decide +kernel
private theorem sole₃_covers :
    ∀ i j : Fin 3, i ≠ j → ∃ s ∈ sole₃, i ∈ s ∧ j ∈ s := by decide +kernel

theorem critical_three : Critical K 3 := by
  let l := sole₃.attach.map (fun s => coordinatePlane (K := K) s.val (sole₃_card _ s.prop))
  have h := coordinate_filling (K := K) sole₃ sole₃_card sole₃_covers
  have hr : 3 ≤ finrank K (spanPlanes l) := by
    change 3 ≤ finrank K (spanPlanes (sole₃.attach.map _))
    rw [h, finrank_top, exteriorPower.finrank_eq, finrank_coord]
    decide
  exact ⟨⟨l, by simp [l, sole₃], hr⟩, ⟨l, by simp [l, sole₃], hr⟩⟩

open ThreePlane in
set_option maxHeartbeats 700000 in
theorem critical_five : Critical K 5 := by
  obtain ⟨u, hu⟩ := exists_graph_extension (K := K) 2 (by decide)
  let l := graphPlanes u
  have hl : l.length = 3 := by simp [l, graphPlanes]
  have hr : 9 ≤ finrank K (spanPlanes l) := by
    have he := hu ⊥ bot_le
    have hep : (⊥ : Submodule K (⋀[K]^2 (Space K (Fin 2)))) ⊔ basePower ⊔
        (⨆ i, powerPiece (graphMap u i).range 2) = spanPlanes l := by
      rw [bot_sup_eq, show l = graphPlanes u from rfl, span_graphPlanes]
    rw [hep, finrank_bot] at he
    exact he
  let W := (LinearMap.inl K (Coord K 2) (Triple K)).range
  let v : Space K (Fin 2) := (0, unitVector 0)
  have hv : v ∉ W := by
    rintro ⟨w, hw⟩
    have he := congrFun (congrArg Prod.snd hw) (0 : Fin 3)
    simp [v, unitVector] at he
  let W' := W ⊔ K ∙ v
  have hdim : finrank K W' = 3 := by
    rw [show W' = W ⊔ K ∙ v from rfl, Submodule.finrank_sup_span_singleton hv]
    rw [show W = (LinearMap.inl K (Coord K 2) (Triple K)).range from rfl,
      LinearMap.finrank_range_of_inj LinearMap.inl_injective, finrank_coord]
  have hmono {A B : Submodule K (Space K (Fin 2))} (h : A ≤ B) :
      powerPiece A 2 ≤ powerPiece B 2 := by
    have he : B.subtype.comp (Submodule.inclusion h) = A.subtype := rfl
    rw [powerPiece_eq_range, powerPiece_eq_range, ← he, map_comp]
    exact LinearMap.range_comp_le_range _ _
  have hOld : oldPower (K := K) (I := Fin 2) ≤ powerPiece W' 2 := by
    rw [oldPower, ← powerPiece_range]
    exact hmono (show W ≤ W' from le_sup_left)
  have h5 : 10 ≤ finrank K (spanPlanes (⟨W', hdim⟩ :: l)) := by
    have hb := hu oldPower le_rfl
    have hdimOld : finrank K (oldPower (K := K) (I := Fin 2)) = 1 := by
      rw [oldPower, LinearMap.finrank_range_of_inj (map_injective_field LinearMap.inl_injective),
        exteriorPower.finrank_eq, finrank_coord]
      decide
    rw [hdimOld] at hb
    let G : Submodule K (⋀[K]^2 (Space K (Fin 2))) :=
      ⨆ i, powerPiece (graphMap u i).range 2
    have hle : oldPower ⊔ basePower ⊔ G ≤ spanPlanes (⟨W', hdim⟩ :: l) := by
      rw [spanPlanes, show l = graphPlanes u from rfl, span_graphPlanes]
      change oldPower ⊔ basePower ⊔ G ≤ powerPiece W' 2 ⊔ (basePower ⊔ G)
      rw [sup_assoc]
      exact sup_le_sup_right hOld _
    exact (show 10 ≤ finrank K ↥(oldPower ⊔ basePower ⊔ G) from hb).trans
      (Submodule.finrank_mono hle)
  have he : finrank K (Coord K 5) = finrank K (Space K (Fin 2)) := by
    rw [finrank_coord, finrank_graphSpace]
  have hlw : Realizes K (Space K (Fin 2)) 3 9 := ⟨l, hl, hr⟩
  have hrw : Realizes K (Space K (Fin 2)) 4 10 := ⟨⟨W', hdim⟩ :: l, by simp [hl], h5⟩
  exact ⟨hlw.of_finrank_eq he, hrw.of_finrank_eq he⟩

theorem critical_all {n : ℕ} (hn : 3 ≤ n) (hn4 : n ≠ 4) : Critical K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h3 : n = 3
    · subst n
      exact critical_three
    by_cases h5 : n = 5
    · subst n
      exact critical_five
    by_cases h7 : n = 7
    · subst n
      exact critical_seven
    have h : n-3+3=n := by omega
    rw [← h]
    exact critical_add_three (by omega) (ih _ (by omega) (by omega) (by omega))

private theorem realizes_prefix [FiniteDimensional K V] {r s : ℕ}
    (hs : Realizes K V s (3*s)) (hr : r ≤ s) : Realizes K V r (3*r) := by
  obtain ⟨l, hl, hd⟩ := hs
  have he : finrank K (spanPlanes l) = 3*l.length := by
    apply (rank_le_nominal l).antisymm
    simpa [hl] using hd
  exact ⟨l.take r, by simp [hl, min_eq_left hr],
    (rank_take_eq l he (by simpa [hl] using hr)).ge⟩

private theorem realizes_padding [FiniteDimensional K V] {r s : ℕ}
    (hs : Realizes K V s ((finrank K V).choose 2)) (hs0 : 0 < s) (hr : s ≤ r) :
    Realizes K V r ((finrank K V).choose 2) := by
  obtain ⟨l, hl, hd⟩ := hs
  have he := (rank_le_ambient l).antisymm hd
  have hl0 : l ≠ [] := fun h => by simp [h] at hl; omega
  let u := l.head hl0
  refine ⟨l ++ List.replicate (r-s) u, ?_, (rank_append_eq_of_filling l _ he).ge⟩
  simp [hl, Nat.add_sub_of_le hr]

theorem realizes_nonexceptional {n r : ℕ} (hn : 3 ≤ n) (hn4 : n ≠ 4) :
    Realizes K (Coord K n) r (min (3*r) (n.choose 2)) := by
  obtain ⟨hl, hu⟩ := critical_all (K := K) hn hn4
  let M := n.choose 2
  have hM : 3 ≤ M := (by decide : 3 ≤ (3 : ℕ).choose 2).trans (Nat.choose_le_choose _ hn)
  by_cases hr : 3*r ≤ M
  · rw [min_eq_left hr]
    exact realizes_prefix hl (by omega)
  · rw [min_eq_right (by omega)]
    have he : finrank K (Coord K n) = n := finrank_coord K n
    have hu' : Realizes K (Coord K n) ((M+2)/3) ((finrank K (Coord K n)).choose 2) := by
      rw [he]
      exact hu
    have hr' := realizes_padding hu' (r := r) (by omega) (by omega)
    rwa [he] at hr'

private theorem power_mono {P Q : Submodule K V} (h : P ≤ Q) :
    powerPiece P 2 ≤ powerPiece Q 2 := by
  have he : Q.subtype.comp (Submodule.inclusion h) = P.subtype := rfl
  rw [powerPiece_eq_range, powerPiece_eq_range, ← he, exteriorPower.map_comp]
  exact LinearMap.range_comp_le_range _ _

theorem rank_two_le_five [FiniteDimensional K V] (hV : finrank K V = 4)
    (a b : Plane K V) :
    finrank K ↥(powerPiece a.val 2 ⊔ powerPiece b.val 2) ≤ 5 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq a.val b.val
  rw [a.property, b.property] at h
  have hd := Submodule.finrank_le (a.val ⊔ b.val)
  rw [hV] at hd
  have hl := Nat.choose_pos (by omega : 2 ≤ finrank K ↥(a.val ⊓ b.val))
  have he := Submodule.finrank_mono
    (le_inf (power_mono (P := a.val ⊓ b.val) inf_le_left)
      (power_mono (P := a.val ⊓ b.val) inf_le_right))
  rw [finrank_powerPiece] at he
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (powerPiece a.val 2) (powerPiece b.val 2)
  rw [finrank_cofactor _ a.property, finrank_cofactor _ b.property] at hsum
  omega

private def supports₄ : List (Finset (Fin 4)) := [{0,1,2}, {0,1,3}, {0,2,3}]
private theorem supports₄_card : ∀ s ∈ supports₄, (s : Finset (Fin 4)).card = 3 := by decide +kernel
private theorem supports₄_covers :
    ∀ i j : Fin 4, i ≠ j → ∃ s ∈ supports₄, i ∈ s ∧ j ∈ s := by decide +kernel

private theorem rank_pair_four :
    5 ≤ finrank K ↥(powerPiece (coordinatePlane (K := K) ({0,1,2} : Finset (Fin 4))
      (by decide)).val 2 ⊔ powerPiece (coordinatePlane (K := K) ({0,1,3} : Finset (Fin 4))
      (by decide)).val 2) := by
  classical
  let b := Pi.basisFun K (Fin 4)
  let P := powerPiece (coordinatePlane (K := K) ({0,1,2} : Finset (Fin 4)) (by decide)).val 2
  let Q := powerPiece (coordinatePlane (K := K) ({0,1,3} : Finset (Fin 4)) (by decide)).val 2
  have hP : finrank K P = 3 := finrank_cofactor _ (coordinatePlane _ _).property
  have hQ : finrank K Q = 3 := finrank_cofactor _ (coordinatePlane _ _).property
  have hPQ : P ⊓ Q = K ∙ b.exteriorPower 2 (⟨{0,1}, by rw [Set.powersetCard.mem_iff]; decide⟩ : powersetCard (Fin 4) 2) := by
    dsimp only [P, Q, coordinatePlane]
    rw [powerPiece_coordinateSpan, powerPiece_coordinateSpan, coordinateSpan_inf]
    have he : ({s : powersetCard (Fin 4) 2 | (↑s.val : Set (Fin 4)) ⊆ ↑({0,1,2} : Finset (Fin 4))} ∩
        {s | (↑s.val : Set (Fin 4)) ⊆ ↑({0,1,3} : Finset (Fin 4))}) = {⟨{0,1}, by rw [Set.powersetCard.mem_iff]; decide⟩} := by
      ext s
      have hu : ({0,1,2} : Finset (Fin 4)) ∩ {0,1,3} = {0,1} := by decide +kernel
      rw [Set.mem_inter_iff, Set.mem_singleton_iff]
      change (s.val ⊆ _ ∧ s.val ⊆ _) ↔ _
      rw [← Finset.subset_inter_iff, hu, powersetCard.eq_iff_subset]
    rw [he, coordinateSpan, Set.image_singleton]
  have he := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hP, hQ, hPQ, finrank_span_singleton (Basis.ne_zero _ _)] at he
  exact (by omega : 5 ≤ finrank K ↥(P ⊔ Q))

/-- The exact dimension-four profile, including the sole deficient order. -/
theorem realizes_four (r : ℕ) :
    Realizes K (Coord K 4) r (if r=2 then 5 else min (3*r) 6) := by
  let u := coordinatePlane (K := K) ({0,1,2} : Finset (Fin 4)) (by decide)
  let v := coordinatePlane (K := K) ({0,1,3} : Finset (Fin 4)) (by decide)
  by_cases hr : r = 2
  · subst r
    refine ⟨[u,v], rfl, ?_⟩
    have he : spanPlanes [u,v] = powerPiece u.val 2 ⊔ powerPiece v.val 2 := by
      rw [spanPlanes, spanPlanes, spanPlanes, sup_bot_eq]
    rw [he]
    exact rank_pair_four
  rw [ite_eq_right hr]
  by_cases h0 : r = 0
  · subst r
    exact ⟨[],rfl, by simp⟩
  by_cases h1 : r = 1
  · subst r
    exact ⟨[u],rfl,by rw [spanPlanes, spanPlanes, sup_bot_eq, finrank_cofactor _ u.property]; decide⟩
  have hh : 3 ≤ r := by omega
  rw [min_eq_right (by omega), ← show (finrank K (Coord K 4)).choose 2 = 6 by rw [finrank_coord]; decide]
  apply realizes_padding (s := 3) _ (by decide) hh
  let l := supports₄.attach.map (fun s => coordinatePlane (K := K) s.val (supports₄_card _ s.prop))
  refine ⟨l, by simp [l, supports₄], ?_⟩
  have hf := coordinate_filling (K := K) supports₄ supports₄_card supports₄_covers
  change _ ≤ finrank K (spanPlanes (supports₄.attach.map _))
  rw [hf, finrank_top, exteriorPower.finrank_eq]

/-- Universal upper bound, attained over every field, for sums of exterior
squares of three-planes. Dimensions and orders are affine. -/
theorem square_interpolation [FiniteDimensional K V] (hV : 3 ≤ finrank K V) (r : ℕ) :
    let d := if finrank K V = 4 ∧ r = 2 then 5 else min (3*r) ((finrank K V).choose 2)
    (∀ l : List (Plane K V), l.length = r → finrank K (spanPlanes l) ≤ d) ∧
    ∃ l : List (Plane K V), l.length = r ∧ finrank K (spanPlanes l) = d := by
  intro d
  have hu (l : List (Plane K V)) (hl : l.length = r) : finrank K (spanPlanes l) ≤ d := by
    dsimp only [d]
    split
    · next ht =>
      have hlen : l.length = 2 := hl.trans ht.2
      rcases l with _ | ⟨a, l⟩
      · simp at hlen
      rcases l with _ | ⟨b, l⟩
      · simp at hlen
      have he : l = [] := by simpa using hlen
      subst l
      have he : spanPlanes [a,b] = powerPiece a.val 2 ⊔ powerPiece b.val 2 := by
        rw [spanPlanes, spanPlanes, spanPlanes, sup_bot_eq]
      rw [he]
      exact rank_two_le_five ht.1 a b
    · exact le_min (hl ▸ rank_le_nominal l) (rank_le_ambient l)
  refine ⟨hu, ?_⟩
  have hr : Realizes K V r d := by
    by_cases h4 : finrank K V = 4
    · change Realizes K V r (if finrank K V = 4 ∧ r=2 then 5 else min (3*r) ((finrank K V).choose 2))
      rw [h4]
      simp only [true_and, show (4 : ℕ).choose 2 = 6 by decide]
      exact Realizes.of_finrank_eq (h4.trans (finrank_coord K 4).symm) (realizes_four r)
    · change Realizes K V r (if finrank K V = 4 ∧ r=2 then 5 else min (3*r) ((finrank K V).choose 2))
      rw [ite_eq_right (fun h => h4 h.1)]
      exact Realizes.of_finrank_eq (finrank_coord K _).symm (realizes_nonexceptional hV h4)
  obtain ⟨l, hl, hd⟩ := hr
  exact ⟨l, hl, (hu l hl).antisymm hd⟩

end

end ExteriorSquare
