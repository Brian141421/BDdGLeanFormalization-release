module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardReplayModel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedGeometry
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SupportedSplit
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare Set

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer SmallBlocks ExteriorOrbit

@[expose] public section

universe u

variable {K : Type u} [Field K]

def appendCoordinate (K : Type u) [Field K] (r : ℕ) :
    ((Fin r → K) × K) ≃ₗ[K] (Fin (r+1) → K) where
  toFun x := Fin.snoc x.1 x.2
  invFun x := (Fin.init x,x (Fin.last r))
  left_inv x := Prod.ext (by ext j; simp [Fin.init]) (by simp)
  right_inv x := Fin.snoc_init_self x
  map_add' x y := by
    funext j
    refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp
  map_smul' c x := by
    funext j
    refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp

def appendMotion (K : Type u) [Field K] (s r : ℕ) :
    (((Ax s → K) × (Fin r → K)) × K) ≃ₗ[K] ((Ax s → K) × (Fin (r+1) → K)) :=
  (LinearEquiv.prodAssoc K (Ax s → K) (Fin r → K) K).trans
    ((LinearEquiv.refl K (Ax s → K)).prodCongr (appendCoordinate K r))

private theorem snoc_forward {s r : ℕ} (hr : s ≤ r) (i : Fin s) :
    (Fin.snoc (forwardDirections (K := K) hr i) 0 : Fin (r+1) → K) =
      forwardDirections (by omega : s ≤ r+1) i := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.snoc_last,forwardDirections, Pi.single_eq_of_ne]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rw [Fin.snoc_castSucc]
    have eq : Fin.castLE (by omega : s ≤ r+1) i = (Fin.castLE hr i).castSucc := rfl
    unfold forwardDirections
    rw [eq]
    by_cases h : k = Fin.castLE hr i
    · subst k
      simp only [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e => h (Fin.castSucc_injective _ e))]

private theorem appendMotion_axis {s r : ℕ} :
    (appendMotion K s r).toLinearMap.comp
      ((LinearMap.inl K ((Ax s → K) × (Fin r → K)) K).comp (LinearMap.inl K (Ax s → K) _)) =
      LinearMap.inl K (Ax s → K) (Fin (r+1) → K) := by
  apply LinearMap.ext
  intro x
  change (x,(Fin.snoc (0 : Fin r → K) 0 : Fin (r+1) → K)) = (x,0)
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp

/-- Adding an unused motion coordinate splits the actual enhancement into
its previous cubic space and the square lines of the same plane tuple. -/
theorem forward_enhancement_append {s r : ℕ} (hs : 1 ≤ s) (hr : s ≤ r) :
    let P := PairFamily.forward (K := K) hs
    let H := (Ax s → K) × (Fin r → K)
    let e := appendMotion K s r
    let L := P.enhancement (forwardDirections hr)
    let R := retainedSquare (forwardPlanes K) (LinearMap.inl K (Ax s → K) (Fin r → K))
    ((L.prod R).map (join (H := H) 2)).map (exteriorPower.map 3 e.toLinearMap) =
      P.enhancement (forwardDirections (by omega : s ≤ r+1)) := by
  dsimp only
  let P := PairFamily.forward (K := K) hs
  let H := (Ax s → K) × (Fin r → K)
  let f := LinearMap.inl K (Ax s → K) (Fin r → K)
  let j := LinearMap.inl K H K
  let e := appendMotion K s r
  let W := (Ax s → K) × (Fin (r+1) → K)
  let g := LinearMap.inl K (Ax s → K) (Fin (r+1) → K)
  let R := retainedSquare (forwardPlanes K) f
  let T := Submodule.span K (range (P.transfer (forwardDirections hr)))
  have leftEq : P.enhancement (forwardDirections hr) = supportedCubic R T := by
    change P.enhancement (forwardDirections hr) = supportedCubic (⨆ i, powerPiece ((forwardPlanes K i).map f) 2) T
    rw [PairFamily.enhancement,supportedCubic_of_wedges]
    simp only [RankedTuple.withComplement_planes]
    rfl
  have productEq : ((supportedCubic R T).prod R).map (join (H := H) 2) =
      (⨆ i, wedgePiece ((forwardPlanes K i).map (j.comp f)) 2) ⊔ T.map (exteriorPower.map 3 j) := by
    rw [← supportedCubic_hyperplane_split]
    simp only [R,retainedSquare,Submodule.map_iSup,powerPiece_map_linear,← Submodule.map_comp]
    exact supportedCubic_of_wedges _ _
  have axes : e.toLinearMap.comp (j.comp f) = g := appendMotion_axis
  have transfer (a : CrossPair s) :
      exteriorPower.map 3 e.toLinearMap (exteriorPower.map 3 j (P.transfer (forwardDirections hr) a)) =
        P.transfer (forwardDirections (by omega : s ≤ r+1)) a := by
    dsimp only [PairFamily.transfer]
    simp only [map_sub,wedgeRight_natural]
    have ev (i : Fin s) : e (j (0,forwardDirections hr i)) =
        (0,forwardDirections (by omega : s ≤ r+1) i) := by
      exact Prod.ext rfl (snoc_forward hr i)
    have vec (x : ⋀[K]^2 (Ax s → K)) :
        exteriorPower.map 2 e.toLinearMap (exteriorPower.map 2 j (exteriorPower.map 2 f x)) =
          exteriorPower.map 2 g x := by
      rw [← LinearMap.comp_apply,← exteriorPower.map_comp,← LinearMap.comp_apply,
        ← exteriorPower.map_comp,LinearMap.comp_assoc,axes]
    change wedgeRight 2 (e (j (0,forwardDirections hr (P.i a)))) _ -
      wedgeRight 2 (e (j (0,forwardDirections hr (P.j a)))) _ = _
    rw [ev,ev,vec]
  rw [leftEq,productEq,Submodule.map_sup,Submodule.map_iSup,PairFamily.enhancement]
  congr 1
  · simp only [RankCertificate.map_wedgePiece_equiv,← Submodule.map_comp,RankedTuple.withComplement_planes]
    change (⨆ i : Fin s, wedgePiece ((forwardPlanes K i).map (e.toLinearMap.comp (j.comp f))) 2) = _
    rw [axes]
    rfl
  · simp only [T,Submodule.map_span,← range_comp,Function.comp_def]
    change Submodule.span K (range (fun a => (exteriorPower.map 3 e.toLinearMap)
      ((exteriorPower.map 3 j) (P.transfer (forwardDirections hr) a)))) =
      Submodule.span K (range (P.transfer (forwardDirections (by omega : s ≤ r+1))))
    rw [funext transfer]

set_option maxHeartbeats 850000 in
/-- A frozen prefix followed by one checked cofactor peel for a whole
forward-enhanced group. The two ranks use the same labelled plane tuple. -/
theorem forward_enhanced_peel_of_child [CharZero K]
    {s n a c b x : ℕ} (hs : 1 ≤ s)
    (room : 3*s+4 ≤ n)
    (child : CubicMixedRank
      (forwardCubicSpace (K := K) (H := Fin n → K) hs (by rw [finrank_coord]; omega))
      a c b (s*(n-2)+loss s+ordinaryCubicNominal n a c b))
    (left : s*(n-2)+loss s+ordinaryCubicNominal n a c b+x ≤ n.choose 3)
    (right : 3*(a+x)+c+s ≤ n.choose 2) :
    CubicMixedRank
      (forwardCubicSpace (K := K) (H := Fin (n+1) → K) hs (by rw [finrank_coord]; omega))
      a c (b+x) (s*(n+1-2)+loss s+ordinaryCubicNominal (n+1) a c (b+x)) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let r := n-2*s
  let H := (Ax s → K) × (Fin r → K)
  let W := (Ax s → K) × (Fin (r+1) → K)
  have hr : s ≤ r := by dsimp [r]; omega
  have hd : finrank K H = n := by
    rw [Module.finrank_prod,finrank_coord,finrank_coord]
    dsimp [r]
    omega
  have dW : finrank K W = n+1 := by
    rw [Module.finrank_prod,finrank_coord,finrank_coord]
    dsimp [r]
    omega
  let P := PairFamily.forward (K := K) hs
  let L := P.enhancement (forwardDirections hr)
  let R := retainedSquare (forwardPlanes K) (LinearMap.inl K (Ax s → K) (Fin r → K))
  let V := Fin n → K
  have related : OrbitRelated L (forwardCubicSpace (K := K) (H := V) hs
      (by rw [finrank_coord]; omega)) :=
    forwardCubicSpace_related hs hr (by rw [finrank_coord]; dsimp [r]; omega) _
  obtain ⟨e,he⟩ := related
  have childRank : CubicMixedRank L a c b (s*(n-2)+loss s+ordinaryCubicNominal n a c b) := by
    have mapped := child.map_equiv e.symm
    rw [← he,show (L.map (exteriorPower.map 3 e.toLinearMap)).map
      (exteriorPower.map 3 e.symm.toLinearMap) = L from by
        rw [← Submodule.map_comp,← exteriorPower.map_comp,LinearEquiv.symm_comp,
          exteriorPower.map_id,Submodule.map_id]] at mapped
    exact mapped
  have square := retained_radial_squares (K := K) (H := H) (a := a+x) (c := c)
    (by omega) (by rwa [hd]) (LinearMap.inl K (Ax s → K) (Fin r → K))
    LinearMap.inl_injective
  have joined := retained_cubic_peel (by rw [hd]; omega) L R (by rwa [hd]) childRank square
  have movedRank := joined.map_equiv (appendMotion K s r)
  have hAppend := forward_enhancement_append (K := K) hs hr
  dsimp only at hAppend
  rw [hAppend] at movedRank
  let Y := Fin (n+1) → K
  have parentModel : OrbitRelated (P.enhancement (forwardDirections (by omega : s ≤ r+1)))
      (forwardCubicSpace (K := K) (H := Y) hs (by rw [finrank_coord]; omega)) :=
    forwardCubicSpace_related hs (by omega : s ≤ r+1)
      (by rw [finrank_coord]; dsimp [r]; omega) _
  obtain ⟨e,he⟩ := parentModel
  have out := movedRank.map_equiv e
  rw [he] at out
  have er : s*(n-2)+loss s+ordinaryCubicNominal n a c b+x+(3*(a+x)+c+s) =
      s*(n+1-2)+loss s+ordinaryCubicNominal (n+1) a c (b+x) := by
    have e₁ : n+1-2 = n-2+1 := by omega
    have e₂ : 3*(n+1)-8 = 3*n-8+3 := by omega
    simp only [ordinaryCubicNominal,e₁,e₂]
    ring
  rwa [er] at out

/-- Start a forward-enhanced peel from a certified ordinary proxy prefix. -/
theorem forward_enhanced_peel_of_prefix [CharZero K]
    {s n a c b x : ℕ} (hs : 1 ≤ s)
    (hn : 10 ≤ n) (room : 3*s+4 ≤ n)
    (proxy : OrdinaryCubicIndependent K n (a+s) c 0)
    (cut : b = 0 ∨ s*(n-2)+loss s+ordinaryCubicNominal n a c 0+(b-1)*4+
      (3*n-8)*3 < n.choose 3)
    (left : s*(n-2)+loss s+ordinaryCubicNominal n a c b+x ≤ n.choose 3)
    (right : 3*(a+x)+c+s ≤ n.choose 2) :
    CubicMixedRank
      (forwardCubicSpace (K := K) (H := Fin (n+1) → K) hs (by rw [finrank_coord]; omega))
      a c (b+x) (s*(n+1-2)+loss s+ordinaryCubicNominal (n+1) a c (b+x)) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply forward_enhanced_peel_of_child hs room _ left right
  have prefixRank := forward_frozen_prefix_of_prefix (K := K) (J := Unit)
    (a := a) (c := c) (b := b) hn (fun _ => s) (fun _ => hs) (fun _ => by omega)
    (by simpa using room) (by simpa using proxy) (by simpa using cut)
  exact (cubicOrbitRank_unit_iff _).mp (by simpa using prefixRank)

end
end BDD.GeneralDegree.CubicAlternative
