module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.PackedSquares
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ProxyFrames
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SingleCommonLine
import Mathlib.Tactic

open Module Set exteriorPower ExteriorSquare exteriorPower.Hyperplane

namespace BDD.GeneralDegree.CubicAlternative

open Multiway ThreePlane ExteriorOrbit UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- Assign the pair-axis rows of a whole forward seed at once. -/
noncomputable def forwardRowsMap {s : ℕ} (w : Fin s → Fin 2 → H) : (Ax s → K) →ₗ[K] H :=
  (Finsupp.linearCombination K (fun j => w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)).comp
    (Pi.basisFun K (Ax s)).repr.toLinearMap

omit [FiniteDimensional K H] in
theorem forwardRowsMap_basis {s : ℕ} (w : Fin s → Fin 2 → H) (i : Fin s) (j : Fin 2) :
    forwardRowsMap w (Pi.basisFun K (Ax s) (finProdFinEquiv (i,j))) = w i j := by
  unfold forwardRowsMap
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,Basis.repr_self,
    Finsupp.linearCombination_single,one_smul,Equiv.symm_apply_apply]

omit [FiniteDimensional K H] in
theorem forwardRowsMap_planes {s : ℕ} (w : Fin s → Fin 2 → H) (i : Fin s) :
    (forwardPlanes K i).map (forwardRowsMap w) = Submodule.span K (range (w i)) := by
  rw [forwardPlanes,coordinateSpan,Submodule.map_span,Set.image_image]
  congr 1
  ext z
  constructor
  · rintro ⟨j,hj,rfl⟩
    have he := (mem_pairAxes i j).mp hj
    obtain ⟨⟨h,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    change (finProdFinEquiv.symm (finProdFinEquiv (h,k))).1 = i at he
    rw [Equiv.symm_apply_apply] at he
    change h = i at he
    subst h
    exact ⟨k,(forwardRowsMap_basis w i k).symm⟩
  · rintro ⟨k,rfl⟩
    refine ⟨finProdFinEquiv (i,k), (mem_pairAxes i _).mpr ?_,forwardRowsMap_basis w i k⟩
    simp

omit [FiniteDimensional K H] in
theorem forwardRowsMap_injective {s : ℕ} (w : Fin s → Fin 2 → H)
    (h : LinearIndependent K (fun p : Fin s × Fin 2 => w p.1 p.2)) :
    Function.Injective (forwardRowsMap (K := K) w) := by
  exact (linearIndependent_iff_injective_finsuppLinearCombination.mp
    (h.comp finProdFinEquiv.symm finProdFinEquiv.symm.injective)).comp
      (Pi.basisFun K (Ax s)).repr.injective

/-- The square part of a retained marked group is computed on its exact
ordered support placement. -/
noncomputable def retainedSquare {B I : Type*} [AddCommGroup B] [Module K B]
    (X : I → Submodule K B) (f : B →ₗ[K] H) : Submodule K (⋀[K]^2 H) :=
  ⨆ i, powerPiece ((X i).map f) 2

omit [FiniteDimensional K H] in
theorem retainedSquare_map {B V I : Type*} [AddCommGroup B] [Module K B]
    [AddCommGroup V] [Module K V] (X : I → Submodule K B) (f : B →ₗ[K] H) (g : H →ₗ[K] V) :
    (retainedSquare X f).map (exteriorPower.map 2 g) =
      ⨆ i, powerPiece ((X i).map (g.comp f)) 2 := by
  rw [retainedSquare,Submodule.map_iSup]
  simp only [powerPiece_map_linear, Submodule.map_comp]

set_option maxHeartbeats 1200000 in
/-- Packed square rank for a retained single tangent group in any ambient
placement, with the ordinary line slots restored afterward. -/
theorem retained_tangent_squares [Infinite K] {s m a c : ℕ} (hm : 5 ≤ m)
    (hd : finrank K H = m+6) (hs : 2*s+2 ≤ m)
    (hb : 3*(a+s)+c ≤ (m+6).choose 2)
    (f : ((Ax s → K)×K) →ₗ[K] H) (hf : Function.Injective f) :
    ∃ (T : Fin a → Plane K H) (C : Fin c → Submodule K H) (g : H ≃ₗ[K] H),
      (∀ i, finrank K (C i) = 2) ∧
      3*(a+s)+c ≤ finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔
        (⨆ i, powerPiece (C i) 2)) ⊔ moved (retainedSquare (fun i => (multiGraph K s).planes i) f) g) := by
  classical
  let A : Unit → SquareKind := fun _ => .multi s
  let B : Empty → SquareKind := Empty.elim
  let z₀ := m-2*s
  let z₁ := m+3
  let V := Space K (PackedIndex B z₁)
  have hn : finrank K V = m+6 := by
    change finrank K (((PackedIndex B z₁) → K) × Triple K) = _
    rw [finrank_prod,finrank_pi,tripleDim,packedIndex_card]
    simp [z₁]
  let d : H ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (hd.trans hn.symm)
  have hA : Fintype.card (PlaneCount A) = s := by
    rw [Fintype.card_sigma]
    change (∑ _ : Unit, Fintype.card (Fin s)) = s
    rw [Fintype.card_fin]
    simp
  have hB : Fintype.card (PlaneCount B) = 0 := by simp [PlaneCount]
  let e₁ : ∀ i : Empty, (B i).seed K →ₗ[K] V := fun i => i.elim
  obtain ⟨T,σ,W,hW,hR⟩ := packed_square_prefix_radials (K := K) (b := a)
    A B hm (show 2 ≤ z₀ by dsimp [z₀]; omega) (show 2 ≤ z₁ by dsimp [z₁]; omega)
    (by simp [A,SquareKind.cost,z₀]; omega) (by simp [z₁])
    (by rw [hA,hB,add_zero]; omega)
    (fun _ => d.toLinearMap.comp f) e₁
    (fun _ => d.injective.comp hf) (fun i => i.elim) c
  rw [hA,hB,add_zero,min_eq_right hb] at hR
  let T' (i : Fin a) := mapPlane d.symm.toLinearMap d.symm.injective (T i)
  let W' (i : Fin c) := (W i).map d.symm.toLinearMap
  let g := (d.trans (σ (.inl ()))).trans d.symm
  let U := retainedSquare (fun i => (multiGraph K s).planes i) f
  refine ⟨T',W',g,fun i => (d.symm.finrank_map_eq _).trans (hW i),?_⟩
  let P₀ := (⨆ i, powerPiece (T i).val 2)
  let P₁ := orbitSum (Sum.elim
    (fun i => ⨆ j, powerPiece ((((A i).graph K).planes j).map (d.toLinearMap.comp f)) 2)
    (fun i : Empty => ⨆ j, powerPiece ((((B i).graph K).planes j).map (e₁ i)) 2)) σ
  let P₂ := ⨆ i, powerPiece (W i) 2
  have hr : 3*(a+s)+c ≤ finrank K ↥((P₀ ⊔ P₁) ⊔ P₂) := hR
  have h₀ : P₀.map (exteriorPower.map 2 d.symm.toLinearMap) =
      ⨆ i, powerPiece (T' i).val 2 := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun _ => powerPiece_map_linear _ _ _
  have h₂ : P₂.map (exteriorPower.map 2 d.symm.toLinearMap) =
      ⨆ i, powerPiece (W' i) 2 := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun _ => powerPiece_map_linear _ _ _
  have h₁ : P₁.map (exteriorPower.map 2 d.symm.toLinearMap) = moved U g := by
    have hP : P₁ = moved (U.map (exteriorPower.map 2 d.toLinearMap)) (σ (.inl ())) := by
      have hz : (⨆ i : Empty, moved ((Sum.elim
          (fun j => ⨆ k, powerPiece ((((A j).graph K).planes k).map (d.toLinearMap.comp f)) 2)
          (fun j : Empty => ⨆ k, powerPiece ((((B j).graph K).planes k).map (e₁ j)) 2)) (.inr i)) (σ (.inr i))) = ⊥ := iSup_of_empty _
      have hu : U.map (exteriorPower.map 2 d.toLinearMap) =
          ⨆ j, powerPiece (((multiGraph K s).planes j).map (d.toLinearMap.comp f)) 2 :=
        retainedSquare_map _ _ _
      dsimp only [P₁]
      rw [orbitSum,iSup_sum,hz,sup_bot_eq,iSup_unique,hu]
      rfl
    rw [hP]
    simp only [moved,← Submodule.map_comp,← exteriorPower.map_comp]
    rfl
  have hi := (UnitTransfer.extEquiv 2 d.symm).finrank_map_eq ((P₀ ⊔ P₁) ⊔ P₂)
  change finrank K ↥(((P₀ ⊔ P₁) ⊔ P₂).map (exteriorPower.map 2 d.symm.toLinearMap)) = _ at hi
  rw [Submodule.map_sup,Submodule.map_sup,h₀,h₁,h₂] at hi
  rw [sup_right_comm]
  rwa [hi]


set_option maxHeartbeats 2000000 in
/-- In degree two, one linear assignment on all pair axes realizes the
marked radial group. Polynomial openness restores all slots to automorphisms. -/
theorem retained_radial_squares [Infinite K] {s a c : ℕ} (hn : 5 ≤ finrank K H)
    (hb : 3*a+c+s ≤ (finrank K H).choose 2)
    (e : (Ax s → K) →ₗ[K] H) (he : Function.Injective e) :
    ∃ (T : Fin a → Plane K H) (C : Fin c → Submodule K H) (g : H ≃ₗ[K] H),
      (∀ i, finrank K (C i) = 2) ∧
      3*a+c+s ≤ finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔
        (⨆ i, powerPiece (C i) 2)) ⊔ moved (retainedSquare (forwardPlanes K) e) g) := by
  obtain ⟨T,D,hD,hR⟩ := square_planes_with_radials (K := K) (a := a) (c := c+s) hn
    (by simpa only [Nat.add_assoc] using hb)
  let W (i : Fin s) := D (i.natAdd c)
  choose w _ hw using fun i : Fin s => full_frame_of_plane (hD (i.natAdd c))
  obtain ⟨aInv,haInv⟩ := LinearMap.exists_leftInverse_of_injective e (LinearMap.ker_eq_bot.mpr he)
  let g₀ := (forwardRowsMap w).comp aInv
  let P : Fin a ⊕ (Fin c ⊕ Unit) → Submodule K (⋀[K]^2 H) :=
    Sum.elim (fun i => powerPiece (T i).val 2)
      (Sum.elim (fun i => powerPiece (D (i.castAdd s)) 2) (fun _ => retainedSquare (forwardPlanes K) e))
  let f : Fin a ⊕ (Fin c ⊕ Unit) → H →ₗ[K] H :=
    Sum.elim (fun _ => LinearMap.id) (Sum.elim (fun _ => LinearMap.id) (fun _ => g₀))
  have hp : 3*a+c+s ≤ finrank K ↥(⨆ i, (P i).map (exteriorPower.map 2 (f i))) := by
    have hg : g₀.comp e = forwardRowsMap w := by
      dsimp only [g₀]
      rw [LinearMap.comp_assoc,haInv,LinearMap.comp_id]
    have heq : (retainedSquare (forwardPlanes K) e).map (exteriorPower.map 2 g₀) =
        ⨆ i, powerPiece (W i) 2 := by
      rw [retainedSquare_map,hg]
      exact iSup_congr fun i => by rw [forwardRowsMap_planes,hw]
    rw [iSup_sum,iSup_sum]
    have hT : (⨆ i : Fin a, (P (.inl i)).map (exteriorPower.map 2 (f (.inl i)))) =
        ⨆ i, powerPiece (T i).val 2 := by
      apply iSup_congr
      intro i
      change (powerPiece (T i).val 2).map (exteriorPower.map 2 LinearMap.id) = _
      rw [exteriorPower.map_id,Submodule.map_id]
    have hC : (⨆ i : Fin c, (P (.inr (.inl i))).map (exteriorPower.map 2 (f (.inr (.inl i))))) =
        ⨆ i : Fin c, powerPiece (D (i.castAdd s)) 2 := by
      apply iSup_congr
      intro i
      change (powerPiece (D (i.castAdd s)) 2).map (exteriorPower.map 2 LinearMap.id) = _
      rw [exteriorPower.map_id,Submodule.map_id]
    rw [hT,hC,iSup_unique (f := fun i : Unit => (P (.inr (.inr i))).map (exteriorPower.map 2 (f (.inr (.inr i)))))]
    have hP : (P (.inr (.inr ()))).map (exteriorPower.map 2 (f (.inr (.inr ())))) =
        (retainedSquare (forwardPlanes K) e).map (exteriorPower.map 2 g₀) := rfl
    rw [hP]
    rw [heq,← PureCone.iSup_partition (fun i => powerPiece (D i) 2)]
    simpa only [Nat.add_assoc] using hR
  obtain ⟨g,hg⟩ := exists_orbit_of_linear_maps (finBasis K H) P ⟨f,hp⟩
  let T' (i : Fin a) := mapPlane (g (.inl i)).toLinearMap (g (.inl i)).injective (T i)
  let C' (i : Fin c) := (D (i.castAdd s)).map (g (.inr (.inl i))).toLinearMap
  refine ⟨T',C',g (.inr (.inr ())),fun i => ((g (.inr (.inl i))).finrank_map_eq _).trans (hD _),?_⟩
  have hr : orbitSum P g = (⨆ i, powerPiece (T' i).val 2) ⊔
      ((⨆ i, powerPiece (C' i) 2) ⊔ moved (retainedSquare (forwardPlanes K) e) (g (.inr (.inr ())))) := by
    rw [orbitSum,iSup_sum,iSup_sum]
    have hT (i : Fin a) : moved (P (.inl i)) (g (.inl i)) = powerPiece (T' i).val 2 :=
      powerPiece_map_linear _ _ _
    have hC (i : Fin c) : moved (P (.inr (.inl i))) (g (.inr (.inl i))) = powerPiece (C' i) 2 :=
      powerPiece_map_linear _ _ _
    rw [iSup_congr hT,iSup_congr hC,iSup_unique (f := fun i : Unit => moved (P (.inr (.inr i))) (g (.inr (.inr i))))]
    rfl
  rw [← sup_assoc] at hr
  exact hr ▸ hg

end
end BDD.GeneralDegree.CubicAlternative
