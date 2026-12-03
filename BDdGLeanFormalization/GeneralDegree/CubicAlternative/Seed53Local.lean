module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ReverseCommonDual
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.Seed53VirtualChain
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare Set Set.powersetCard

namespace BDD.GeneralDegree.CubicAlternative

open Multiway PacketData UnitTransfer Reverse

@[expose] public section

universe u

variable {K : Type u} [Field K]

private theorem coordinateSpan_map_basis {V W ι κ : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (b : Basis ι K V) (c : Basis κ K W) (f : V →ₗ[K] W) (j : ι → κ) (P : Set ι)
    (h : ∀ i, f (b i) = c (j i)) :
    (coordinateSpan b P).map f = coordinateSpan c (j '' P) := by
  unfold coordinateSpan
  rw [Submodule.map_span,Set.image_image,Set.image_image,show (fun x => f (b x)) = (fun x => c (j x)) from funext h]

private theorem splitLast_basis_inl (n : ℕ) (i : Fin n) :
    splitLast (K := K) n (Pi.basisFun K (Fin n) i,0) =
      Pi.basisFun K (Fin (n+1)) i.castSucc := by
  funext j
  refine Fin.lastCases ?_ (fun u => ?_) j
  · change Fin.snoc (α := fun _ => K) (Pi.basisFun K (Fin n) i) 0 (Fin.last n) = _
    rw [Fin.snoc_last,Pi.basisFun_apply,Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
  · change Fin.snoc (α := fun _ => K) (Pi.basisFun K (Fin n) i) 0 u.castSucc = _
    rw [Fin.snoc_castSucc]
    simp only [Pi.basisFun_apply]
    by_cases h : i = u
    · subst u; simp
    · rw [Pi.single_eq_of_ne (Ne.symm h),Pi.single_eq_of_ne (fun he => h (Fin.castSucc_inj.mp he.symm))]

def seed53BaseCoord : (((Ax 4 → K) × K) × K) ≃ₗ[K] (Ax 5 → K) :=
  ((splitLast (K := K) 8).prodCongr (LinearEquiv.refl K K)).trans (splitLast 9)

/-- The coordinate order is the four ordered pairs followed by the two
motion coordinates. The second motion is the distinguished dual line. -/
noncomputable def seed53DualCoord : Dual K (((Ax 4 → K) × K) × K) ≃ₗ[K] (Ax 5 → K) :=
  (seed53BaseCoord (K := K)).symm.dualMap.trans (dualCoordinates K 5)

def seed53LastAxes : Set (Ax 5) := {i | i.val < 9}

def seed53PairComplement (j : Fin 4) : Set (Ax 5) :=
  (fun i : Ax 4 => i.castLE (by decide : 4*2 ≤ 5*2)) '' ((pairAxes j : Set (Ax 4))ᶜ)

private theorem seed53_coord_hyperplane :
    (LinearMap.inl K ((Ax 4 → K) × K) K).range.map (seed53BaseCoord (K := K)).toLinearMap =
      coordinateSpan (Pi.basisFun K (Ax 5)) seed53LastAxes := by
  let f := LinearMap.inl K (Fin 9 → K) K
  let b := Pi.basisFun K (Fin 9)
  have he : (seed53BaseCoord (K := K)).toLinearMap.comp (LinearMap.inl K ((Ax 4 → K) × K) K) =
      ((splitLast (K := K) 9).toLinearMap.comp f).comp (splitLast (K := K) 8).toLinearMap := rfl
  rw [← LinearMap.range_comp,he,LinearMap.range_comp,LinearEquiv.range]
  rw [← Basis.span_eq b,← Set.image_univ]
  change (coordinateSpan b Set.univ).map ((splitLast (K := K) 9).toLinearMap.comp f) = _
  rw [coordinateSpan_map_basis b (Pi.basisFun K (Ax 5)) _ Fin.castSucc _
    (splitLast_basis_inl 9)]
  rw [Set.image_univ]
  congr 1
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact j.isLt
  · intro h
    exact ⟨⟨i.val,h⟩,rfl⟩

private theorem seed53_coord_planes (j : Fin 4) :
    ((((reverseTuple K (s := 4) (by decide)).addComplement).planes j).map
      (LinearMap.inl K ((Ax 4 → K) × K) K)).map (seed53BaseCoord (K := K)).toLinearMap =
      coordinateSpan (Pi.basisFun K (Ax 5)) (seed53PairComplement j) := by
  change ((((reverseTuple K (s := 4) (by decide)).planes j).map
    (LinearMap.inl K (Ax 4 → K) K)).map (LinearMap.inl K ((Ax 4 → K) × K) K)).map
      (seed53BaseCoord (K := K)).toLinearMap = _
  rw [reverseTuple_planes,← Submodule.map_comp,← Submodule.map_comp]
  exact coordinateSpan_map_basis _ _ _ (fun i : Ax 4 => i.castLE (by decide)) _ (fun i => by
    change splitLast (K := K) 9 (splitLast (K := K) 8 (Pi.basisFun K (Ax 4) i,0),0) =
      Pi.basisFun K (Ax 5) (i.castLE (by decide))
    rw [splitLast_basis_inl,splitLast_basis_inl]
    rfl)

private theorem seed53_dual_hyperplane :
    (LinearMap.inl K ((Ax 4 → K) × K) K).range.dualAnnihilator.map
      (seed53DualCoord (K := K)).toLinearMap =
        coordinateSpan (Pi.basisFun K (Ax 5)) seed53LastAxesᶜ := by
  rw [show (seed53DualCoord (K := K)).toLinearMap =
      (dualCoordinates K 5).toLinearMap.comp (seed53BaseCoord (K := K)).symm.dualMap.toLinearMap from rfl,
    Submodule.map_comp,← SmallBlocks.annihilator_map_between,seed53_coord_hyperplane,coordinateAnnihilator_map]

private theorem seed53_dual_planes (j : Fin 4) :
    ((((reverseTuple K (s := 4) (by decide)).addComplement).planes j).map
      (LinearMap.inl K ((Ax 4 → K) × K) K)).dualAnnihilator.map
       (seed53DualCoord (K := K)).toLinearMap =
        coordinateSpan (Pi.basisFun K (Ax 5)) (seed53PairComplement j)ᶜ := by
  rw [show (seed53DualCoord (K := K)).toLinearMap =
      (dualCoordinates K 5).toLinearMap.comp (seed53BaseCoord (K := K)).symm.dualMap.toLinearMap from rfl,
    Submodule.map_comp,← SmallBlocks.annihilator_map_between,seed53_coord_planes,coordinateAnnihilator_map]

/-- The basis supports of the small reverse enhancement in seed-53 order. -/
def seed53LocalSupport : Set (powersetCard (Ax 5) 3) :=
  {u | 1 ≤ supportCount u.val seed53LastAxesᶜ ∨
    ∃ j : Fin 4, (u.val : Set (Ax 5)) ⊆ (seed53PairComplement j)ᶜ}

noncomputable def seed53LocalSpace (K : Type u) [Field K] :
    Submodule K (⋀[K]^3 (Ax 5 → K)) :=
  coordinateSpan ((Pi.basisFun K (Ax 5)).exteriorPower 3) seed53LocalSupport

/-- The local two-motion dual space is supported on exactly the indicated
coordinate triples. -/
theorem seed53_local_dual_le :
    let Z := (LinearMap.inl K ((Ax 4 → K) × K) K).range
    let W (j : Fin 4) := (((reverseTuple K (s := 4) (by decide)).addComplement).planes j).map
      (LinearMap.inl K ((Ax 4 → K) × K) K)
    ((degreeFiltration Z.dualAnnihilator 3 1) ⊔ ⨆ j, powerPiece (W j).dualAnnihilator 3).map
      (exteriorPower.map 3 (seed53DualCoord (K := K)).toLinearMap) ≤ seed53LocalSpace K := by
  dsimp only
  rw [Submodule.map_sup,Submodule.map_iSup]
  apply sup_le
  · refine (map_degreeFiltration_le _ _ (by decide)).trans ?_
    rw [seed53_dual_hyperplane,degreeFiltration_coordinateSpan]
    apply Submodule.span_mono
    apply Set.image_mono
    exact fun _ h => Or.inl h
  · apply iSup_le
    intro j
    rw [powerPiece_map_linear,seed53_dual_planes,powerPiece_coordinateSpan]
    apply Submodule.span_mono
    apply Set.image_mono
    exact fun _ h => Or.inr ⟨j,h⟩

/-- A coordinate in the dual of an included reverse plane either belongs
to the ordered pair or to one of the two motion axes. -/
def seed53PairAllowed (j : Fin 4) (x : Fin 10) : Prop :=
  ∀ i : Fin 8, i.val ≠ x.val ∨ i ∈ pairAxes j

instance (j : Fin 4) (x : Fin 10) : Decidable (seed53PairAllowed j x) := by
  unfold seed53PairAllowed
  infer_instance

private theorem seed53_pair_allowed (j : Fin 4) (x : Fin 10)
    (hx : x ∈ (seed53PairComplement j)ᶜ) : seed53PairAllowed j x := by
  intro i
  by_cases h : i.val = x.val
  · right
    by_contra hn
    exact hx ⟨i,hn,Fin.ext h⟩
  · exact Or.inl h

/-- Kernel check of the support dictionary, involving only the 120
increasing triples on the ten local axes. -/
private theorem seed53_scalar_support :
    ∀ x y z : Fin 10, x < y → y < z →
      (x = 9 ∨ y = 9 ∨ z = 9 ∨
        ∃ j : Fin 4, seed53PairAllowed j x ∧ seed53PairAllowed j y ∧ seed53PairAllowed j z) →
      ∃ i : Fin (seedAt 53).extras.size, (seedAt 53).extras[i.val]! = (x.val,y.val,z.val) := by
  decide +kernel

private theorem seed53_support_row (u : powersetCard (Ax 5) 3) (hu : u ∈ seed53LocalSupport) :
    ∃ i : Fin (seedAt 53).extras.size, ∀ j : Fin 3,
      (rowCoords (checkedExtraRow (seedAt 53) i (seedAt_extras 53)) j).val =
        (ofFinEmbEquiv.symm u j).val := by
  let w := ofFinEmbEquiv.symm u
  have hw (j : Fin 3) : w j ∈ u.val := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨j,rfl⟩
  have allowed : w 0 = 9 ∨ w 1 = 9 ∨ w 2 = 9 ∨
      ∃ j : Fin 4, seed53PairAllowed j (w 0) ∧ seed53PairAllowed j (w 1) ∧
        seed53PairAllowed j (w 2) := by
    rcases hu with hs | ⟨j,hj⟩
    · classical
      change 0 < supportCount u.val seed53LastAxesᶜ at hs
      obtain ⟨x,hx⟩ := Finset.card_pos.mp hs
      obtain ⟨hx',hx''⟩ := (@Finset.mem_filter (Ax 5) (· ∈ seed53LastAxesᶜ)
        (Classical.decPred _) u.val x).mp hx
      have he : x = (9 : Fin 10) := by
        apply Fin.ext
        have h := x.isLt
        change ¬x.val < 9 at hx''
        change x.val = 9
        omega
      obtain ⟨j,hj⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mpr hx'
      change w j = x at hj
      fin_cases j
      · exact Or.inl (hj.trans he)
      · exact Or.inr (Or.inl (hj.trans he))
      · exact Or.inr (Or.inr (Or.inl (hj.trans he)))
    · exact Or.inr (Or.inr (Or.inr ⟨j,seed53_pair_allowed j _ (hj (hw 0)),
        seed53_pair_allowed j _ (hj (hw 1)),seed53_pair_allowed j _ (hj (hw 2))⟩))
  obtain ⟨i,hi⟩ := seed53_scalar_support (w 0) (w 1) (w 2)
    (w.strictMono (by decide)) (w.strictMono (by decide)) allowed
  rw [checkedExtraRow_coords (seedAt 53) i (seedAt_extras 53)] at hi
  refine ⟨i,?_⟩
  intro j
  fin_cases j
  · exact congrArg Prod.fst hi
  · exact congrArg (fun z => z.2.1) hi
  · exact congrArg (fun z => z.2.2) hi

theorem coordinatePairMap_basis_axis {s n : ℕ} (h : 2*s ≤ n) (i : Ax s) :
    coordinatePairMap (K := K) h (Pi.basisFun K (Ax s) i) =
      Pi.basisFun K (Fin n) (i.castLE (by omega)) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [coordinatePairMap,forwardRowsMap_basis]
  rfl

/-- Every local coordinate cube is one of the actual archived seed rows. -/
theorem seed53_local_le_background :
    (seed53LocalSpace K).map (exteriorPower.map 3
      (coordinatePairMap (K := K) (s := 5) (n := 48) (by decide))) ≤ seed53Background K := by
  rw [seed53LocalSpace,coordinateSpan,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  obtain ⟨i,hi⟩ := seed53_support_row u hu
  let row := checkedExtraRow (seedAt 53) i (seedAt_extras 53)
  have he : exteriorPower.map 3 (coordinatePairMap (K := K) (s := 5) (n := 48) (by decide))
      ((Pi.basisFun K (Ax 5)).exteriorPower 3 u) =
      (Pi.basisFun K (Fin (seedAt 53).n)).exteriorPower 3 (rowSupport row) := by
    rw [exteriorPower.basis_apply,exteriorPower.basis_apply,ιMulti_family,ιMulti_family,map_apply_ιMulti]
    congr 1
    funext j
    rw [Function.comp_apply,Function.comp_apply,coordinatePairMap_basis_axis]
    have eq := congrFun (rowSupport_coords row) j
    change Pi.basisFun K (Fin 48) ((ofFinEmbEquiv.symm u j).castLE (by decide)) =
      Pi.basisFun K (Fin 48) (ofFinEmbEquiv.symm (rowSupport row) j)
    rw [show ofFinEmbEquiv.symm (rowSupport row) j = rowCoords row j from eq]
    exact congrArg (Pi.basisFun K (Fin 48)) (Fin.ext (hi j).symm)
  have hm : (Pi.basisFun K (Fin (seedAt 53).n)).exteriorPower 3 (rowSupport row) ∈
      seedExtraSpace K 53 := Submodule.subset_span ⟨i,rfl⟩
  exact (Eq.mpr (congrArg (fun y : ↥(⋀[K]^3 (Fin 48 → K)) => y ∈ seed53Background K) he) hm)

abbrev Seed53SplitAmbient (K : Type u) [Field K] := ((Coordinates K (Ax 4 → K) 45 × K) × K)

private theorem seed_extra_finrank_le (i : Fin 54) :
    finrank K (seedExtraSpace K i) ≤ (seedAt i).extras.size := by
  classical
  unfold seedExtraSpace
  exact (finrank_span_le_card _).trans (by
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le _).trans_eq (Fintype.card_fin _))

private theorem seed53_background_finrank_le : finrank K (seed53Background K) ≤ 40 :=
  seed_extra_finrank_le 53

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
/-- The actual complementary-dual cubic subsystem of the reverse split
at the marked left branch of the Gr(4,57) record. -/
theorem seed53_reverse_split_cubic [CharZero K] (hs : SeedRankOK (53 : Fin 54))
    (vol : (⋀[K]^(finrank K (Seed53SplitAmbient K)) (Seed53SplitAmbient K)) ≃ₗ[K] K)
    (hd : 52+3 = finrank K (Seed53SplitAmbient K)) :
    CubicMixedRank
      (((((PairFamily.reverse (K := K) (s := 4) (by decide)).common 45).enhancement
        (reverseDirections (n := 2) (by decide))).map
        (exteriorPower.map 52 (splitTwo (K := K) (H := Coordinates K (Ax 4 → K) 45)).toLinearMap)).map
        (complementDuality vol hd).toLinearMap) 130 0 1356 25874 := by
  let V := Seed53SplitAmbient K
  let B := ((Ax 4 → K) × K) × K
  let P := PairFamily.reverse (K := K) (s := 4) (by decide)
  let v : Fin 4 → Fin 2 → K := reverseDirections (by decide)
  let Q := (((P.common 45).enhancement v).map
    (exteriorPower.map 52 (splitTwo (K := K) (H := Coordinates K (Ax 4 → K) 45)).toLinearMap)).map
    (complementDuality vol hd).toLinearMap
  change CubicMixedRank Q 130 0 1356 25874
  let Z := (LinearMap.inl K ((Ax 4 → K) × K) K).range
  let W (j : Fin 4) := (((reverseTuple K (s := 4) (by decide)).addComplement).planes j).map
    (LinearMap.inl K ((Ax 4 → K) × K) K)
  let L := degreeFiltration Z.dualAnnihilator 3 1 ⊔ ⨆ j, powerPiece (W j).dualAnnihilator 3
  let c := seed53DualCoord (K := K)
  let p : V →ₗ[K] B := ((forgetCommon 45).prodMap LinearMap.id).prodMap LinearMap.id
  let i : B →ₗ[K] V := ((includeCommon 45).prodMap LinearMap.id).prodMap LinearMap.id
  have ps : Function.Surjective p := by
    rintro ⟨⟨x,a⟩,b⟩
    refine ⟨i ((x,a),b),?_⟩
    exact congrArg (fun y : Ax 4 → K => ((y,a),b))
      (LinearMap.congr_fun (forgetCommon_includeCommon 45) x)
  let g := p.dualMap.comp c.symm.toLinearMap
  have hg : Function.Injective g := (LinearMap.dualMap_injective_of_surjective ps).comp c.symm.injective
  have hQ : Q ≤ L.map (exteriorPower.map 3 p.dualMap) :=
    reverse_common_dual_in_local P 45 hd.symm vol
  have hl : L.map (exteriorPower.map 3 c.toLinearMap) ≤ seed53LocalSpace K := seed53_local_dual_le
  have ht := Submodule.map_mono (f := exteriorPower.map 3 g) hl
  have gc : g.comp c.toLinearMap = p.dualMap := by
    apply LinearMap.ext
    intro x
    change p.dualMap (c.symm (c x)) = p.dualMap x
    rw [c.symm_apply_apply]
  rw [← Submodule.map_comp,← exteriorPower.map_comp,gc] at ht
  let b := coordinatePairMap (K := K) (s := 5) (n := 48) (by decide)
  let a := coordinatePairMap (K := K) (s := 24) (n := 55) (by decide)
  let f := a.comp b
  have hf : Function.Injective f :=
    (coordinatePairMap_injective (by decide)).comp (coordinatePairMap_injective (by decide))
  have ha := Submodule.map_mono (f := exteriorPower.map 3 a) (seed53_local_le_background (K := K))
  rw [← Submodule.map_comp,← exteriorPower.map_comp] at ha
  have ha' : (seed53LocalSpace K).map (exteriorPower.map 3 f) ≤ seed53Placed K (by decide : 48 ≤ 55) := ha
  let d : (Fin 55 → K) ≃ₗ[K] Dual K V :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,← hd,finrank_coord])
  obtain ⟨e,he⟩ := SmallBlocks.extend_embeddings d f g hf hg
  have hm := Submodule.map_mono (f := exteriorPower.map 3 e.toLinearMap) ha'
  rw [← Submodule.map_comp,← exteriorPower.map_comp,he] at hm
  have hle := hQ.trans (ht.trans hm)
  have hQrank : finrank K Q = 40 := by
    dsimp only [Q]
    rw [LinearEquiv.finrank_map_eq,← (Submodule.equivMapOfInjective _
      (exteriorPower.map_injective_field (n := 52) (splitTwo (K := K)
        (H := Coordinates K (Ax 4 → K) 45)).injective) _).finrank_eq,
      (P.common 45).enhancement_rank v (reverseDirections_injective (by decide))]
    decide +kernel
  have hrank : finrank K ((seed53Placed K (by decide : 48 ≤ 55)).map
      (exteriorPower.map 3 e.toLinearMap)) ≤ finrank K Q := by
    rw [hQrank,← (Submodule.equivMapOfInjective _
      (exteriorPower.map_injective_field (n := 3) e.injective) _).finrank_eq,seed53Placed]
    exact (Submodule.finrank_map_le _ _).trans seed53_background_finrank_le
  rw [Submodule.eq_of_le_of_finrank_le hle hrank]
  exact (seed53_historical_chain_rank hs).map_equiv e

end
end BDD.GeneralDegree.CubicAlternative
