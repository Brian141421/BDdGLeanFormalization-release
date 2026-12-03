module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardPeelChain
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks ExteriorOrbit UnitTransfer

@[expose] public section

universe u

private theorem family_tail {J L : Type*} [CompleteLattice L] {s : J → ℕ} {S : ℕ}
    (v : (Σ j, Fin (s j)) ≃ Fin S) (A : Fin S → L) :
    (⨆ j, ⨆ i : Fin (s j), A (v ⟨j,i⟩)) = ⨆ i, A i :=
  (iSup_sigma (f := fun z => A (v z))).symm.trans v.iSup_comp

set_option maxHeartbeats 1800000 in
/-- Pack the quadratic radial lines of any labelled family. The auxiliary
linear maps assign ordered pairs of rows, and openness supplies one
invertible map for each whole slot. -/
theorem retained_radial_family_squares {K H : Type u} [Field K] [Infinite K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {J : Type*} [Fintype J]
    (s : J → ℕ) {a c : ℕ} (hn : 5 ≤ finrank K H)
    (hb : 3*a+c+(∑ j, s j) ≤ (finrank K H).choose 2)
    (e : ∀ j, (Ax (s j) → K) →ₗ[K] H) (he : ∀ j, Function.Injective (e j)) :
    ∃ (T : Fin a → Plane K H) (C : Fin c → Submodule K H) (g : J → H ≃ₗ[K] H),
      (∀ i, finrank K (C i) = 2) ∧
      3*a+c+(∑ j, s j) ≤ finrank K ↥(((⨆ i, powerPiece (T i).val 2) ⊔
        (⨆ i, powerPiece (C i) 2)) ⊔
        orbitSum (fun j => retainedSquare (forwardPlanes K) (e j)) g) := by
  classical
  let S := ∑ j, s j
  let v : (Σ j, Fin (s j)) ≃ Fin S := (Fintype.equivFin _).trans
    (finCongr (by simp [S,Fintype.card_sigma]))
  obtain ⟨T,D,hD,hR⟩ := square_planes_with_radials (K := K) (a := a) (c := c+S) hn
    (by simpa only [Nat.add_assoc] using hb)
  let W (j : J) (i : Fin (s j)) := D ((v ⟨j,i⟩).natAdd c)
  choose w hw₀ hw using fun j i => full_frame_of_plane (hD ((v ⟨j,i⟩).natAdd c))
  choose inv hinv using fun j =>
    LinearMap.exists_leftInverse_of_injective (e j) (LinearMap.ker_eq_bot.mpr (he j))
  let f₀ (j : J) := (forwardRowsMap (w j)).comp (inv j)
  let R (j : J) := retainedSquare (forwardPlanes K) (e j)
  have heq (j : J) : (R j).map (exteriorPower.map 2 (f₀ j)) = ⨆ i, powerPiece (W j i) 2 := by
    have comp : (f₀ j).comp (e j) = forwardRowsMap (w j) := by
      dsimp only [f₀]
      rw [LinearMap.comp_assoc,hinv,LinearMap.comp_id]
    change (retainedSquare (forwardPlanes K) (e j)).map (exteriorPower.map 2 (f₀ j)) = _
    rw [retainedSquare_map,comp]
    exact iSup_congr fun i => by rw [forwardRowsMap_planes,hw]
  let P : Fin a ⊕ Fin c ⊕ J → Submodule K (⋀[K]^2 H) :=
    Sum.elim (fun i => powerPiece (T i).val 2)
      (Sum.elim (fun i => powerPiece (D (i.castAdd S)) 2) R)
  let f : Fin a ⊕ Fin c ⊕ J → H →ₗ[K] H :=
    Sum.elim (fun _ => LinearMap.id) (Sum.elim (fun _ => LinearMap.id) f₀)
  have hp : 3*a+c+S ≤ finrank K ↥(⨆ i, (P i).map (exteriorPower.map 2 (f i))) := by
    rw [iSup_sum,iSup_sum]
    have tEq (i : Fin a) : (P (.inl i)).map (exteriorPower.map 2 (f (.inl i))) =
        powerPiece (T i).val 2 := by
      change Submodule.map (exteriorPower.map 2 LinearMap.id) _ = _
      rw [exteriorPower.map_id,Submodule.map_id]
      rfl
    have cEq (i : Fin c) : (P (.inr (.inl i))).map (exteriorPower.map 2 (f (.inr (.inl i)))) =
        powerPiece (D (i.castAdd S)) 2 := by
      change Submodule.map (exteriorPower.map 2 LinearMap.id) _ = _
      rw [exteriorPower.map_id,Submodule.map_id]
      rfl
    rw [iSup_congr tEq,iSup_congr cEq]
    change _ ≤ finrank K ↥(_ ⊔ (_ ⊔ ⨆ j, (R j).map (exteriorPower.map 2 (f₀ j))))
    rw [iSup_congr heq]
    have tail : (⨆ j, ⨆ i : Fin (s j), powerPiece (W j i) 2) =
        ⨆ i : Fin S, powerPiece (D (i.natAdd c)) 2 :=
      family_tail v (fun i => powerPiece (D (i.natAdd c)) 2)
    rw [tail,← PureCone.iSup_partition (fun i => powerPiece (D i) 2)]
    simpa only [Nat.add_assoc] using hR
  obtain ⟨g,hg⟩ := exists_orbit_of_linear_maps (finBasis K H) P ⟨f,hp⟩
  let T' (i : Fin a) := mapPlane (g (.inl i)).toLinearMap (g (.inl i)).injective (T i)
  let C' (i : Fin c) := (D (i.castAdd S)).map (g (.inr (.inl i))).toLinearMap
  let G (j : J) := g (.inr (.inr j))
  refine ⟨T',C',G,fun i => ((g (.inr (.inl i))).finrank_map_eq _).trans (hD _),?_⟩
  have hr : orbitSum P g = ((⨆ i, powerPiece (T' i).val 2) ⊔
      (⨆ i, powerPiece (C' i) 2)) ⊔ orbitSum R G := by
    rw [orbitSum,iSup_sum,iSup_sum]
    have hT (i : Fin a) : moved (P (.inl i)) (g (.inl i)) = powerPiece (T' i).val 2 :=
      powerPiece_map_linear _ _ _
    have hC (i : Fin c) : moved (P (.inr (.inl i))) (g (.inr (.inl i))) = powerPiece (C' i) 2 :=
      powerPiece_map_linear _ _ _
    rw [iSup_congr hT,iSup_congr hC,sup_assoc]
    rfl
  exact hr ▸ hg

private theorem joined_transport_orbit {K H V : Type u} [Field K]
    [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
    (L : Submodule K (⋀[K]^3 H)) (R : Submodule K (⋀[K]^2 H)) (e : H ≃ₗ[K] V) :
    OrbitRelated (p := 3) (H := H × K) (V := V × K) ((L.prod R).map (join 2))
      (((L.map (exteriorPower.map 3 e.toLinearMap)).prod
        (R.map (exteriorPower.map 2 e.toLinearMap))).map (join 2)) := by
  refine ⟨e.prodCongr (LinearEquiv.refl K K),?_⟩
  rw [join_map_subspace,LinearEquiv.coe_prodCongr,LinearMap.prodMap_map_prod]
  rfl

set_option maxHeartbeats 1000000 in
/-- Use a separate comparison for each template, while the actual peel
still acts on paired cubic and square subspaces by the same map. -/
theorem forward_peel_model {K H V : Type u} [Field K]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {s r : ℕ} (hs : 1 ≤ s) (hr : s ≤ r)
    (e : ((Ax s → K) × (Fin r → K)) ≃ₗ[K] H)
    (hd : finrank K V = s*2+(r+1)) (room : 3*s ≤ finrank K V) :
    let L := (PairFamily.forward (K := K) hs).enhancement (forwardDirections hr)
    let R := retainedSquare (forwardPlanes K) (LinearMap.inl K (Ax s → K) (Fin r → K))
    OrbitRelated (p := 3) (H := H × K) (V := V) (((L.map (exteriorPower.map 3 e.toLinearMap)).prod
      (R.map (exteriorPower.map 2 e.toLinearMap))).map (join 2))
      (forwardCubicSpace (K := K) (H := V) hs room) := by
  let P := PairFamily.forward (K := K) hs
  let L := P.enhancement (forwardDirections hr)
  let R := retainedSquare (forwardPlanes K) (LinearMap.inl K (Ax s → K) (Fin r → K))
  have append : OrbitRelated (p := 3) (H := ((Ax s → K) × (Fin r → K)) × K)
      (V := (Ax s → K) × (Fin (r+1) → K)) ((L.prod R).map (join 2))
      (P.enhancement (forwardDirections (by omega : s ≤ r+1))) :=
    ⟨appendMotion K s r,forward_enhancement_append hs hr⟩
  exact (joined_transport_orbit L R e).symm.trans (append.trans (forwardCubicSpace_related hs (by omega) hd room))

set_option maxHeartbeats 850000 in
/-- One pure peel for a labelled family of forward enhanced radial
blocks. Each block retains all of its motion terms in the hyperplane. -/
theorem forward_family_peel_of_child {K : Type u} [Field K] [CharZero K]
    {J : Type*} [Fintype J] {n a c b x : ℕ} (s : J → ℕ)
    (hs : ∀ j, 1 ≤ s j) (hn : 5 ≤ n) (room : ∀ j, 3*s j ≤ n)
    (child : CubicOrbitRank
      (fun j => forwardCubicSpace (K := K) (H := Fin n → K) (hs j)
        (by rw [finrank_coord]; exact room j))
      a c b ((∑ j, (s j*(n-2)+loss (s j)))+ordinaryCubicNominal n a c b))
    (left : (∑ j, (s j*(n-2)+loss (s j)))+ordinaryCubicNominal n a c b+x ≤ n.choose 3)
    (right : 3*(a+x)+c+(∑ j, s j) ≤ n.choose 2) :
    CubicOrbitRank
      (fun j => forwardCubicSpace (K := K) (H := Fin (n+1) → K) (hs j)
        (by rw [finrank_coord]; have := room j; omega))
      a c (b+x) ((∑ j, (s j*(n+1-2)+loss (s j)))+ordinaryCubicNominal (n+1) a c (b+x)) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := Fin n → K
  let V := Fin (n+1) → K
  have hH : finrank K H = n := finrank_coord K _
  have hV : finrank K V = n+1 := finrank_coord K _
  let r (j : J) := n-2*s j
  have hr (j : J) : s j ≤ r j := by have := room j; dsimp [r]; omega
  let B (j : J) := (Ax (s j) → K) × (Fin (r j) → K)
  have hd (j : J) : finrank K (B j) = n := by
    have := room j
    change finrank K ((Ax (s j) → K) × (Fin (r j) → K)) = n
    rw [Module.finrank_prod,finrank_coord,finrank_coord]
    dsimp [r]
    omega
  let e (j : J) : B j ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ ((hd j).trans hH.symm)
  let f (j : J) : (Ax (s j) → K) →ₗ[K] H :=
    (e j).toLinearMap.comp (LinearMap.inl K (Ax (s j) → K) (Fin (r j) → K))
  let L (j : J) : Submodule K (⋀[K]^3 H) :=
    ((PairFamily.forward (K := K) (hs j)).enhancement (forwardDirections (hr j))).map
      (exteriorPower.map 3 (e j).toLinearMap)
  let R (j : J) : Submodule K (⋀[K]^2 H) := retainedSquare (forwardPlanes K) (f j)
  have lrel (j : J) : OrbitRelated (L j) (forwardCubicSpace (K := K) (H := H) (hs j)
      (by rw [hH]; exact room j)) := by
    have hdim : finrank K H = s j*2+r j := by rw [hH]; have := room j; dsimp [r]; omega
    exact (show OrbitRelated _ (L j) from ⟨e j,rfl⟩).symm.trans
      (forwardCubicSpace_related (hs j) (hr j) hdim _)
  have packed := retained_radial_family_squares s (a := a+x) (c := c)
    (by rw [hH]; omega) (by rwa [hH]) f
    (fun j => (e j).injective.comp LinearMap.inl_injective)
  have joined := retained_cubic_orbit_peel (by rw [hH]; omega) L R (by rwa [hH])
    (CubicOrbitRank.of_related lrel child) packed
  have comparison (j : J) : OrbitRelated
      (forwardCubicSpace (K := K) (H := V) (hs j) (by rw [hV]; have := room j; omega))
      (((L j).prod (R j)).map (join 2)) := by
    have hdim : finrank K V = s j*2+(r j+1) := by rw [hV]; have := room j; dsimp [r]; omega
    have h := forward_peel_model (hs j) (hr j) (e j) hdim
      (by rw [hV]; have := room j; omega)
    dsimp only at h
    rw [retainedSquare_map] at h
    exact h.symm
  let E : (H × K) ≃ₗ[K] V := appendCoordinate K n
  have out := joined.transport_retemplate E comparison
  have er : (∑ j, (s j*(n-2)+loss (s j)))+ordinaryCubicNominal n a c b+x+
      (3*(a+x)+c+(∑ j, s j)) =
      (∑ j, (s j*(n+1-2)+loss (s j)))+ordinaryCubicNominal (n+1) a c (b+x) := by
    rw [ordinaryCubicNominal,ordinaryCubicNominal,show n+1-2 = n-2+1 by omega,
      show 3*(n+1)-8 = 3*n-8+3 by omega]
    simp only [Nat.mul_add,Nat.mul_one]
    rw [show (∑ j, (s j*(n-2)+s j+loss (s j))) =
        (∑ j, (s j*(n-2)+loss (s j)))+(∑ j, s j) from by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ac_rfl]
    ring
  rwa [er] at out

end
end BDD.GeneralDegree.CubicAlternative
