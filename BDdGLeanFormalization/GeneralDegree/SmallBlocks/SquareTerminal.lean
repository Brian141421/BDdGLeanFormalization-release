module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SquareOrbits
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.Projections
import BDdGLeanFormalization.GeneralDegree.UnitDualOrbit
import Mathlib.Tactic

/-! # Actual annihilator-orbit witnesses for an accepted grouped-square terminal -/

open Module Set exteriorPower ExteriorSquare
namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

universe w
variable {K H : Type w} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

theorem fivePlane_dim (K : Type*) [Field K] (i : Fin 3) : finrank K (fivePlane K i) = 3 := by
  apply le_antisymm
  · rw [fivePlane,frameMap_range]
    simpa only [Set.finrank,Fintype.card_fin] using (finrank_range_le_card (R := K)
      (fun j : Fin 3 => fun k : Fin 7 => (SeedData.intEntry (SeedData.Five.frames.getD i.val []) j.val k.val : K)))
  · have h := Submodule.finrank_map_le (fiveGraphMap K) (fivePlane K i)
    rw [five_graph_planes, LinearMap.finrank_range_of_inj (ThreePlane.graphMap_injective _ _),
      Module.finrank_pi,Fintype.card_fin] at h
    exact h

theorem twoPlane_dim (K : Type*) [Field K] (i : Fin 4) : finrank K (twoPlane K i) = 3 := by
  apply le_antisymm
  · rw [twoPlane,frameMap_range]
    simpa only [Set.finrank,Fintype.card_fin] using (finrank_range_le_card (R := K)
      (fun j : Fin 3 => fun k : Fin 9 => (SeedData.intEntry (SeedData.Two.frames.getD i.val []) j.val k.val : K)))
  · have h := Submodule.finrank_map_le (twoGraphMap K) (twoPlane K i)
    rw [two_graph_planes, LinearMap.finrank_range_of_inj (ThreePlane.graphMap_injective _ _),
      Module.finrank_pi,Fintype.card_fin] at h
    exact h

noncomputable def fiveDualCone (p : ℕ) (e : (Fin 7 → K) →ₗ[K] H) :
    Submodule K (⋀[K]^(p+1) (Dual K H)) :=
  ⨆ i, wedgePiece ((fivePlane K i).map e).dualAnnihilator p

noncomputable def twoDualCone (p : ℕ) (e : (Fin 9 → K) →ₗ[K] H) :
    Submodule K (⋀[K]^(p+1) (Dual K H)) :=
  ⨆ i, wedgePiece ((twoPlane K i).map e).dualAnnihilator p

/-- A full filling in the actual exterior degree of the dual cone terminal.
The canonical templates are the annihilators of the supplied primal seeds. -/
def DualConeFills (p a b u v : ℕ) (e₅ : (Fin 7 → K) →ₗ[K] H)
    (e₂ : (Fin 9 → K) →ₗ[K] H) : Prop :=
  ∃ (T : Fin a → Submodule K (Dual K H)) (C : Fin b → Submodule K (Dual K H))
    (g₅ : Fin u → Dual K H ≃ₗ[K] Dual K H) (g₂ : Fin v → Dual K H ≃ₗ[K] Dual K H),
    (∀ i, finrank K (T i) = p+1) ∧ (∀ i, finrank K (C i) = p) ∧
    (((⨆ i, wedgePiece (T i) p) ⊔ (⨆ i, wedgePiece (C i) p)) ⊔
      ExteriorOrbit.orbitSum (fun _ => fiveDualCone p e₅) g₅) ⊔
      ExteriorOrbit.orbitSum (fun _ => twoDualCone p e₂) g₂ = ⊤

set_option maxHeartbeats 600000 in
theorem packed_dual_filling [Infinite K] {p a b u v n : ℕ} {l : List ℕ}
    (hd : 2+(p+1) = finrank K H) (hn : finrank K H = n+2*a) (ha : a ≤ 1)
    (pack : Packed n u v l) (hb : 3*(b+3*u+4*v) = n.choose 2)
    (e₅ : (Fin 7 → K) →ₗ[K] H) (e₂ : (Fin 9 → K) →ₗ[K] H)
    (he₅ : Function.Injective e₅) (he₂ : Function.Injective e₂) :
    DualConeFills p a b u v e₅ e₂ := by
  obtain ⟨T,C,g₅,g₂,hT,hC,hfill⟩ := packed_square_orbits hn ha pack hb e₅ e₂ he₅ he₂
  have htop : finrank K (⋀[K]^(finrank K H) H) = 1 := by
    rw [exteriorPower.finrank_eq,Nat.choose_self]
  let vol := (nonempty_linearEquiv_of_finrank_eq_one (R := K) htop).some.symm
  let D := complementDuality vol hd
  let t (i : Fin a) := (T i).dualAnnihilator
  let c (i : Fin b) := (C i).dualAnnihilator
  have ht (i : Fin a) : finrank K (t i) = p+1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (T i)
    change finrank K (T i)+finrank K (t i)=finrank K H at h
    rw [hT i] at h
    omega
  have hc (i : Fin b) : finrank K (c i) = p := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (C i)
    change finrank K (C i)+finrank K (c i)=finrank K H at h
    rw [hC i] at h
    omega
  have hT' (i : Fin a) : (wedgePiece (T i) 1).map D.toLinearMap = wedgePiece (t i) p :=
    map_tangent_complementDuality vol hd (T i) (hT i)
  have hC' (i : Fin b) : (powerPiece (C i) 2).map D.toLinearMap = wedgePiece (c i) p :=
    map_cofactor_complementDuality vol hd (C i) (hC i)
  have hf (i : Fin u) : (fiveSquare ((g₅ i).toLinearMap.comp e₅)).map D.toLinearMap =
      (fiveDualCone p e₅).map (exteriorPower.map (p+1) (g₅ i).symm.dualMap.toLinearMap) := by
    simp only [fiveSquare,fiveDualCone,Submodule.map_iSup,Submodule.map_comp]
    apply iSup_congr
    intro j
    have h : finrank K (((fivePlane K j).map e₅).map (g₅ i).toLinearMap) = 3 := by
      rw [(g₅ i).finrank_map_eq,← (Submodule.equivMapOfInjective _ he₅ _).finrank_eq,fivePlane_dim]
    rw [show (powerPiece (((fivePlane K j).map e₅).map (g₅ i).toLinearMap) 2).map D.toLinearMap =
      wedgePiece (((fivePlane K j).map e₅).map (g₅ i).toLinearMap).dualAnnihilator p from
      map_cofactor_complementDuality vol hd _ h,
      UnitTransfer.annihilator_map_equiv,RankCertificate.map_wedgePiece_equiv]
  have hs (i : Fin v) : (twoSquare ((g₂ i).toLinearMap.comp e₂)).map D.toLinearMap =
      (twoDualCone p e₂).map (exteriorPower.map (p+1) (g₂ i).symm.dualMap.toLinearMap) := by
    simp only [twoSquare,twoDualCone,Submodule.map_iSup,Submodule.map_comp]
    apply iSup_congr
    intro j
    have h : finrank K (((twoPlane K j).map e₂).map (g₂ i).toLinearMap) = 3 := by
      rw [(g₂ i).finrank_map_eq,← (Submodule.equivMapOfInjective _ he₂ _).finrank_eq,twoPlane_dim]
    rw [show (powerPiece (((twoPlane K j).map e₂).map (g₂ i).toLinearMap) 2).map D.toLinearMap =
      wedgePiece (((twoPlane K j).map e₂).map (g₂ i).toLinearMap).dualAnnihilator p from
      map_cofactor_complementDuality vol hd _ h,
      UnitTransfer.annihilator_map_equiv,RankCertificate.map_wedgePiece_equiv]
  refine ⟨t,c,fun i => (g₅ i).symm.dualMap,fun i => (g₂ i).symm.dualMap,ht,hc,?_⟩
  have he := congrArg (fun S : Submodule K (⋀[K]^2 H) => S.map D.toLinearMap) hfill
  simpa only [Submodule.map_sup,Submodule.map_iSup,hT',hC',hf,hs,
    Submodule.map_top,LinearEquiv.range,ExteriorOrbit.orbitSum] using he

/-- Mathematical rank consequence of the original terminal checker, for the
actual dual cone orbits on the chosen embedded FIVE and TWO seeds. -/
theorem groupedSquare_dual_fills [Infinite K] {s : MixedState} {allocation : List ℕ}
    {u v p : ℕ} (hp : s.degree = p+1) (hH : finrank K H = s.degree+2)
    (hb : s.blocks = blocks u v) (hc : Terminal.check s (.groupedSquare allocation) = true)
    (e₅ : (Fin 7 → K) →ₗ[K] H) (e₂ : (Fin 9 → K) →ₗ[K] H)
    (he₅ : Function.Injective e₅) (he₂ : Function.Injective e₂) :
    DualConeFills p s.tangents s.cones u v e₅ e₂ := by
  obtain ⟨_,_,_,_,_,_,_,ha,he,⟨pack⟩⟩ := groupedSquare_facts hb hc
  have hd : 2*(s.tangents) ≤ s.degree+2 := by omega
  apply packed_dual_filling (by omega) (by omega : finrank K H = s.degree+2-2*s.tangents+2*s.tangents)
    ha pack he e₅ e₂ he₅ he₂

/-- Include the first coordinates of a seed and set all additional coordinates to zero. -/
def includeCoordinates (K : Type*) [Field K] (m n : ℕ) : (Fin m → K) →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i => if h : i.val < m then LinearMap.proj ⟨i.val,h⟩ else 0

theorem includeCoordinates_injective (K : Type*) [Field K] {m n : ℕ} (h : m ≤ n) :
    Function.Injective (includeCoordinates K m n) := by
  intro x y he
  funext i
  have hv := congrFun he (i.castLE h)
  simpa [includeCoordinates,i.isLt] using hv

private theorem coord_grouped_square [Infinite K] {s : MixedState} {allocation : List ℕ}
    {u v : ℕ} (hq : 8 ≤ s.degree) (hb : s.blocks = blocks u v)
    (hc : Terminal.check s (.groupedSquare allocation) = true) :
    DualConeFills (s.degree-1) s.tangents s.cones u v
      (includeCoordinates K 7 (s.degree+2)) (includeCoordinates K 9 (s.degree+2)) :=
  groupedSquare_dual_fills (by omega) (finrank_coord K _) hb hc _ _
    (includeCoordinates_injective K (by omega)) (includeCoordinates_injective K (by omega))

end
end BDD.GeneralDegree.SmallBlocks

namespace BDD.GeneralDegree
open SmallBlocks

/-- An accepted two-layer FIVE/TWO terminal has a full exterior filling
in the actual dual cone templates, with no numerical rank input. -/
public theorem Terminal.groupedSquare_five_two_fills {K : Type*} [Field K] [CharZero K]
    {s : MixedState} {allocation : List ℕ} {u v : ℕ}
    (hq : 8 ≤ s.degree) (hb : s.blocks = blocks u v)
    (hc : Terminal.check s (.groupedSquare allocation) = true) :
    DualConeFills (s.degree-1) s.tangents s.cones u v
      (includeCoordinates K 7 (s.degree+2)) (includeCoordinates K 9 (s.degree+2)) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact coord_grouped_square hq hb hc

end BDD.GeneralDegree
