module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticMarkedPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardReplayModel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SingleCommonReplay
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks UnitTransfer FixedRectangular ExteriorOrbit

@[expose] public section

universe u

variable {K : Type u} [Field K]

/-- Transport the ordinary planes and the whole marked orbit together. -/
theorem quartic_mixed_transport {V W : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    {a c b r : ℕ} (e : V ≃ₗ[K] W) (Q : Submodule K (⋀[K]^4 V))
    (T : Fin a → Submodule K V) (C : Fin c → Submodule K V) (Z : Fin b → Submodule K V)
    (rank : r ≤ finrank K ↥(Q ⊔ ((⨆ i, wedgePiece (T i) 3) ⊔ ⨆ i, wedgePiece (C i) 3) ⊔
      ⨆ i, powerPiece (Z i) 4)) :
    r ≤ finrank K ↥(Q.map (exteriorPower.map 4 e.toLinearMap) ⊔
      ((⨆ i, wedgePiece ((T i).map e.toLinearMap) 3) ⊔
        ⨆ i, wedgePiece ((C i).map e.toLinearMap) 3) ⊔
      ⨆ i, powerPiece ((Z i).map e.toLinearMap) 4) := by
  let A := Q ⊔ ((⨆ i, wedgePiece (T i) 3) ⊔ ⨆ i, wedgePiece (C i) 3) ⊔ ⨆ i, powerPiece (Z i) 4
  have he := (extEquiv 4 e).finrank_map_eq A
  change finrank K (A.map (exteriorPower.map 4 e.toLinearMap)) = finrank K A at he
  have htan (P : Fin a → Submodule K V) : (⨆ i, wedgePiece (P i) 3).map
      (exteriorPower.map 4 e.toLinearMap) = ⨆ i, wedgePiece ((P i).map e.toLinearMap) 3 := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv e _ 3
  have hcone : (⨆ i, wedgePiece (C i) 3).map (exteriorPower.map 4 e.toLinearMap) =
      ⨆ i, wedgePiece ((C i).map e.toLinearMap) 3 := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv e _ 3
  have hco : (⨆ i, powerPiece (Z i) 4).map (exteriorPower.map 4 e.toLinearMap) =
      ⨆ i, powerPiece ((Z i).map e.toLinearMap) 4 := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun i => powerPiece_map_linear _ _ _
  dsimp only [A] at he
  rw [Submodule.map_sup,Submodule.map_sup,Submodule.map_sup,htan,hcone,hco] at he
  exact rank.trans_eq he.symm

set_option maxHeartbeats 1300000 in
/-- The actual one-common-line enhanced family admits a mixed quartic
prefix with cones selected before the transverse cofactor extension. -/
theorem direct_quartic_marked_rank [Infinite K] {s m a c b R : ℕ} (hs : 1 ≤ s)
    (hm : 5 ≤ m) (ht : 0 < a+c) (hb : 0 < b)
    (cubic : s*(s*2+(s+m)-2)+loss s+(a+c-1)*4+12 < (s*2+(s+m)).choose 3)
    (quartic : ∃ T : Fin (a+c) → Submodule K ((Ax s → K) × (Fin (s+m) → K)),
      (∀ i, finrank K (T i)=4) ∧ (a+c)*(1+4*(s*2+(s+m)-4)) ≤
        finrank K ↥(⨆ i, wedgePiece (T i) 3))
    (background : s*(s*2+(s+m)-2)+loss s ≤ R)
    (prefixBound : R ≤ s*(s*2+(s+m)-2)+loss s+
      a*(1+4*(s*2+(s+m)+1-4))+c*(s*2+(s+m)+1-3))
    (cut : R+(b-1)*5+(1+4*(s*2+(s+m)+1-4))*4 < (s*2+(s+m)+1).choose 4) :
    let V := ((Ax s → K) × K) × (Fin (s+m) → K)
    let Q := ((PairFamily.forward (K := K) hs).addCommon).enhancement
      (forwardDirections (show s ≤ s+m by omega))
    ∃ (T : Fin a → Submodule K V) (C : Fin c → Submodule K V) (Z : Fin b → Submodule K V),
      (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
        (∀ i, finrank K (Z i) = 5) ∧
      R+b*5 ≤ finrank K ↥(Q ⊔ ((⨆ i, wedgePiece (T i) 3) ⊔ ⨆ i, wedgePiece (C i) 3) ⊔
        ⨆ i, powerPiece (Z i) 4) := by
  let A := Ax s → K
  let H := Fin (s+m) → K
  let U := A × H
  let V := (A × K) × H
  let P := PairFamily.forward (K := K) hs
  let dirs : Fin s → H := forwardDirections (show s ≤ s+m by omega)
  let N := P.enhancement dirs
  let Q := P.addCommon.enhancement dirs
  let n := s*2+(s+m)
  have dn : finrank K U = n := by rw [Module.finrank_prod, finrank_coord, finrank_coord]
  let e := motionSupportEquiv K A s m
  let N' := N.map (exteriorPower.map 3 e.toLinearMap)
  have nh : finrank K N = s*(n-2)+loss s := by
    have d := P.enhancement_rank dirs (forwardDirections_injective _)
    change finrank K N = s*(s*2-2+(s+m))+loss s at d
    rwa [show s*2-2+(s+m) = n-2 by dsimp [n]; omega] at d
  have nh' : finrank K N' = s*(n-2)+loss s := ((extEquiv 3 e).finrank_map_eq N).trans nh
  have proper : N' ≠ ⊤ := by
    intro he
    rw [he,finrank_top,exteriorPower.finrank_eq,← e.finrank_eq,dn] at nh'
    change s*(n-2)+loss s+(a+c-1)*4+12 < n.choose 3 at cubic
    omega
  obtain ⟨B,hB,hr⟩ := frozen_background_cofactors ht N'
    (forward_enhancement_stable (K := K) hs) proper
    (by rw [finrank_coord]; omega : 3+1 ≤ finrank K (Fin m → K))
    (by rw [nh',← e.finrank_eq,dn]; exact cubic)
  have cubic' : ∃ W : Fin (a+c) → Submodule K U, (∀ i, finrank K (W i) = 4) ∧
      s*(n-2)+loss s+4*(a+c) ≤ finrank K ↥(N ⊔ ⨆ i, powerPiece (W i) 3) := by
    refine ⟨fun i => (B i).map e.symm.toLinearMap,fun i => (e.symm.finrank_map_eq _).trans (hB i),?_⟩
    have rank := (extEquiv 3 e.symm).finrank_map_eq (N' ⊔ ⨆ i, powerPiece (B i) 3)
    change finrank K ((N' ⊔ ⨆ i, powerPiece (B i) 3).map
      (exteriorPower.map 3 e.symm.toLinearMap)) = _ at rank
    have eq : (⨆ i, powerPiece (B i) 3).map (exteriorPower.map 3 e.symm.toLinearMap) =
        ⨆ i, powerPiece ((B i).map e.symm.toLinearMap) 3 := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => powerPiece_map_linear _ _ _
    rw [Submodule.map_sup,eq] at rank
    have inv : N'.map (exteriorPower.map 3 e.symm.toLinearMap) = N := by
      rw [show N' = N.map (exteriorPower.map 3 e.toLinearMap) from rfl,← Submodule.map_comp,
        ← exteriorPower.map_comp,LinearEquiv.symm_comp,exteriorPower.map_id,Submodule.map_id]
    rw [inv] at rank
    rw [nh', Nat.mul_comm (a+c) 4] at hr
    exact hr.trans_eq rank.symm
  obtain ⟨T,dimT,hL,hR⟩ := quartic_cubic_proxy_simultaneous (K := K) (H := U)
    (by rw [dn]; dsimp [n]; omega) N quartic cubic'
  let Q₀ := ((⊥ : Submodule K (⋀[K]^4 U)).prod N).map (join 3)
  let T₀ (i : Fin (a+c)) := (T i).map (LinearMap.inl K U K)
  have dt (i : Fin (a+c)) : finrank K (T₀ i) = 4 :=
    ((Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm).trans (dimT i)
  have capU : finrank K (U × K) = n+1 := by rw [Module.finrank_prod,dn,finrank_self]
  have pre : R+c*(1+4*(finrank K (U × K)-4)-(finrank K (U × K)-3)) ≤
      finrank K ↥(Q₀ ⊔ ⨆ i, wedgePiece (T₀ i) 3) := by
    rw [sup_comm,quartic_common_line_rank,capU]
    have hsum := Nat.add_le_add hL (by rwa [sup_comm] at hR : s*(n-2)+loss s+4*(a+c) ≤
      finrank K ↥((⨆ i, powerPiece (T i) 3) ⊔ N))
    apply le_trans _ hsum
    change R ≤ s*(n-2)+loss s+a*(1+4*(n+1-4))+c*(n+1-3) at prefixBound
    have hn4 : 4 ≤ n := by dsimp [n]; omega
    have e₁ : 1+4*(n+1-4) = (1+4*(n-4))+4 := by omega
    have e₂ : n+1-3 ≤ 1+4*(n+1-4) := by omega
    have hp := Nat.add_le_add_right prefixBound (c*(1+4*(n+1-4)-(n+1-3)))
    calc
      _ ≤ _ := hp
      _ = _ := by
        have e₃ : c*(n+1-3)+c*(1+4*(n+1-4)-(n+1-3)) =
            c*(1+4*(n+1-4)) := by rw [← Nat.mul_add]; congr 1; omega
        change s*(n-2)+loss s+a*(1+4*(n+1-4))+c*(n+1-3)+
          c*(1+4*(n+1-4)-(n+1-3)) = (a+c)*(1+4*(n-4))+(s*(n-2)+loss s+4*(a+c))
        rw [add_assoc (s*(n-2)+loss s+a*(1+4*(n+1-4))),e₃,e₁]
        ring
  obtain ⟨T₁,C₁,hT₁,hC₁,hpre⟩ := quartic_shrink_cone_slots Q₀ T₀ dt pre
  let f := insertCommonFactor (K := K) (H := A) (V := H)
  let g := motionSupportEquiv K (A × K) s m
  let F := f.trans g
  let Q' := Q.map (exteriorPower.map 4 g.toLinearMap)
  have qeq : Q₀.map (exteriorPower.map 4 F.toLinearMap) = Q' := by
    rw [show F.toLinearMap = g.toLinearMap.comp f.toLinearMap from rfl,exteriorPower.map_comp,
      Submodule.map_comp]
    exact congrArg (Submodule.map (exteriorPower.map 4 g.toLinearMap)) (P.enhanced_common_placement dirs)
  let T₂ (i : Fin a) := (T₁ i).map F.toLinearMap
  let C₂ (i : Fin c) := (C₁ i).map F.toLinearMap
  have empty {V' : Type u} [AddCommGroup V'] [Module K V'] (E : Fin 0 → Submodule K V') :
      (⨆ i, powerPiece (E i) 4) = ⊥ := iSup_of_empty _
  have rank₂ := quartic_mixed_transport (r := R) F Q₀ T₁ C₁
    (fun i : Fin 0 => i.elim0) (by rwa [empty, sup_bot_eq])
  rw [qeq, empty, sup_bot_eq] at rank₂
  let W : Fin (a+c) → Submodule K (((A × K) × (Fin s → K)) × (Fin m → K)) := Fin.addCases T₂ C₂
  let M := 1+4*(n+1-4)
  have dim : finrank K (((A × K) × (Fin s → K)) × (Fin m → K)) = n+1 :=
    F.finrank_eq.symm.trans capU
  have dimQ : finrank K Q' = s*(n-2)+loss s := by
    rw [show finrank K Q' = finrank K Q from (extEquiv 4 g).finrank_map_eq Q]
    have r := P.addCommon.enhancement_rank dirs (forwardDirections_injective _)
    change finrank K Q = s*(s*2-2+(s+m))+loss s at r
    rwa [show s*2-2+(s+m) = n-2 by dsimp [n]; omega] at r
  have stable : InvariantSubmodule.Stable (pointwiseAction K ((A × K) × (Fin s → K))
      (Fin m → K) 4) Q' := by
    apply enhancement_stable_of_support
    · intro x
      rfl
    · intro i
      funext j
      change dirs i (Fin.natAdd s j) = 0
      apply Pi.single_eq_of_ne
      intro h
      have hh := congrArg Fin.val h
      simp at hh
      omega
  have proper' : Q' ≠ ⊤ := by
    intro e
    rw [e,finrank_top,exteriorPower.finrank_eq,dim] at dimQ
    change s*(n-2)+loss s ≤ R at background
    change R+(b-1)*5+M*4 < (n+1).choose 4 at cut
    omega
  have hW : ∀ i, finrank K (wedgePiece (W i) 3) ≤ M := by
    apply Fin.addCases
    · intro i
      rw [show W (i.castAdd c) = T₂ i from Fin.addCases_left ..,
        finrank_tangent _ ((F.finrank_map_eq _).trans (hT₁ i)),dim]
    · intro i
      rw [show W (i.natAdd a) = C₂ i from Fin.addCases_right ..,
        finrank_cone _ ((F.finrank_map_eq _).trans (hC₁ i)),dim]
      dsimp [M]
      omega
  have hWW (S : Fin (a+c) → Submodule K (((A × K) × (Fin s → K)) × (Fin m → K))) :
      (⨆ i, wedgePiece (S i) 3) = (⨆ i : Fin a, wedgePiece (S (i.castAdd c)) 3) ⊔
        ⨆ i : Fin c, wedgePiece (S (i.natAdd a)) 3 := PureCone.iSup_partition _
  have wLeft (i : Fin a) : W (i.castAdd c) = T₂ i := Fin.addCases_left ..
  have wRight (i : Fin c) : W (i.natAdd a) = C₂ i := Fin.addCases_right ..
  have rwW : (⨆ i, wedgePiece (W i) 3) = (⨆ i, wedgePiece (T₂ i) 3) ⊔
      ⨆ i, wedgePiece (C₂ i) 3 := by
    rw [hWW W, iSup_congr (fun i => congrArg (fun U => wedgePiece U 3) (wLeft i)),
      iSup_congr (fun i => congrArg (fun U => wedgePiece U 3) (wRight i))]
  obtain ⟨W',Z,dW,dZ,rank⟩ := frozen_tangents_cofactors (p := 3) (t := b) (R := R) (P := M) hb Q' stable
    proper' (by rw [finrank_coord]; exact hm) W hW (by dsimp [M,n]; omega)
    (by rw [rwW]; exact rank₂) (by rwa [dim])
  rw [hWW W'] at rank
  have qback : Q'.map (exteriorPower.map 4 g.symm.toLinearMap) = Q := by
    rw [show Q' = Q.map (exteriorPower.map 4 g.toLinearMap) from rfl,← Submodule.map_comp,
      ← exteriorPower.map_comp,LinearEquiv.symm_comp,exteriorPower.map_id,Submodule.map_id]
  have out := quartic_mixed_transport g.symm Q' (fun i : Fin a => W' (i.castAdd c))
    (fun i : Fin c => W' (i.natAdd a)) Z rank
  rw [qback] at out
  refine ⟨fun i => (W' (i.castAdd c)).map g.symm.toLinearMap,
    fun i => (W' (i.natAdd a)).map g.symm.toLinearMap,fun i => (Z i).map g.symm.toLinearMap,
    ?_,?_,fun i => (g.symm.finrank_map_eq _).trans (dZ i),out⟩
  · intro i
    rw [g.symm.finrank_map_eq,dW,wLeft]
    exact (F.finrank_map_eq _).trans (hT₁ i)
  · intro i
    rw [g.symm.finrank_map_eq,dW,wRight]
    exact (F.finrank_map_eq _).trans (hC₁ i)

section SignedSlots

variable {H : Type u} [AddCommGroup H] [Module K H] [FiniteDimensional K H] {G : Type*}

/-- Place the direct quartic witnesses in their signed split slots and
add the remaining radial lines. -/
theorem direct_quartic_right_orbit_family {a b α β r : ℕ}
    (hn : 4 ≤ finrank K H)
    (X Y Z : Submodule K H) (hX : finrank K X = 5) (hY : finrank K Y = 4)
    (hZ : finrank K Z = 3) (R : G → Submodule K (⋀[K]^4 H))
    (h : ∃ g : G → H ≃ₗ[K] H,
      ∃ (T : Fin (a-α) → Submodule K H) (C : Fin (b-β) → Submodule K H)
        (B : Fin α → Submodule K H),
      (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
        (∀ i, finrank K (B i) = 5) ∧
        r ≤ finrank K ↥(orbitSum R g ⊔ ((⨆ i, wedgePiece (T i) 3) ⊔
          (⨆ i, wedgePiece (C i) 3)) ⊔ ⨆ i, powerPiece (B i) 4)) :
    ∃ g : SplitSlots a b α β G → H ≃ₗ[K] H,
      min ((finrank K H).choose 4) (r+β) ≤ finrank K ↥(orbitSum
        (splitSlots (fun _ => powerPiece X 4) (fun _ => wedgePiece Y 3)
          (fun _ => powerPiece Y 4) (fun _ => wedgePiece Z 3) R) g) := by
  obtain ⟨marked,T,C,B,hT,hC,hB,hr⟩ := h
  let P := orbitSum R marked ⊔ ((⨆ i, wedgePiece (T i) 3) ⊔ (⨆ i, wedgePiece (C i) 3)) ⊔
    ⨆ i, powerPiece (B i) 4
  have hP : r ≤ finrank K P := hr
  obtain ⟨W,hW,hw⟩ := radial_padding hn P β
  rw [exteriorPower.finrank_eq] at hw
  choose gx hgx using fun i => exists_equiv_map_plane X (B i) (hX.trans (hB i).symm)
  choose gt hgt using fun i => exists_equiv_map_plane Y (T i) (hY.trans (hT i).symm)
  choose gr hgr using fun i => exists_equiv_map_plane Y (W i) (hY.trans (hW i).symm)
  choose gc hgc using fun i => exists_equiv_map_plane Z (C i) (hZ.trans (hC i).symm)
  let g : SplitSlots a b α β G → H ≃ₗ[K] H := splitSlots gx gt gr gc marked
  refine ⟨g,?_⟩
  rw [orbitSum_splitSlots]
  have eB (i) : moved (powerPiece X 4) (gx i) = powerPiece (B i) 4 := by
    rw [moved,powerPiece_map_linear,hgx]
  have eT (i) : moved (wedgePiece Y 3) (gt i) = wedgePiece (T i) 3 := by
    rw [moved,RankCertificate.map_wedgePiece_equiv,hgt]
  have eW (i) : moved (powerPiece Y 4) (gr i) = powerPiece (W i) 4 := by
    rw [moved,powerPiece_map_linear,hgr]
  have eC (i) : moved (wedgePiece Z 3) (gc i) = wedgePiece (C i) 3 := by
    rw [moved,RankCertificate.map_wedgePiece_equiv,hgc]
  change _ ≤ finrank K ↥((⨆ i, moved (powerPiece X 4) (gx i)) ⊔
    (⨆ i, moved (wedgePiece Y 3) (gt i)) ⊔ (⨆ i, moved (powerPiece Y 4) (gr i)) ⊔
    (⨆ i, moved (wedgePiece Z 3) (gc i)) ⊔ (orbitSum R marked))
  rw [iSup_congr eB,iSup_congr eT,iSup_congr eW,iSup_congr eC]
  have he : (⨆ i, powerPiece (B i) 4) ⊔ (⨆ i, wedgePiece (T i) 3) ⊔
      (⨆ i, powerPiece (W i) 4) ⊔ (⨆ i, wedgePiece (C i) 3) ⊔ orbitSum R marked =
      P ⊔ ⨆ i, powerPiece (W i) 4 := by
    dsimp only [P]
    ac_rfl
  rw [he,hw]
  exact min_le_min le_rfl (Nat.add_le_add_right hP β)

end SignedSlots

set_option maxHeartbeats 850000 in
/-- The actual direct quintic enhanced split has its entire marked block
in the quartic right space with one common coordinate. -/
theorem forwardEnhanced_quartic_model [CharZero K] {H : Type u} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {s m : ℕ} (hs : 3 ≤ s)
    (hn : finrank K H = s*2+(s+m)+1) :
    let h := s*2+(s+m)-3
    ∃ M : SplitModel K H _ _
      (correlatedTemplateAt K 5 h .enhanced false (.multi s))
      (correlatedTemplateAt K 5 (h-1) .cone false (.multi s))
      (s*(h+1)+loss s) false,
      OrbitRelated (((PairFamily.forward (K := K) (s := s) (by omega)).addCommon).enhancement
        (forwardDirections (show s ≤ s+m by omega))) M.right := by
  dsimp only
  let h := s*2+(s+m)-3
  let P := PairFamily.forward (K := K) (s := s) (by omega)
  have hc : s*2-2 ≤ h+1 := by dsimp [h]; omega
  have nr : h+1-(s*2-2) = s+m := by dsimp [h]; omega
  have room : s ≤ h+1-(s*2-2) := by rw [nr]; omega
  let v : Fin s → Fin (h+1-(s*2-2)) → K := forwardDirections room
  let M := P.enhancedSplit (W := Coord K (5+(h-1))) 1 h hc v (forwardDirections_injective room)
  have hp : P.enhancedTemplate (q := 5) (h := h) (by decide) hc v =
      correlatedTemplateAt K 5 h .enhanced false (.multi s) := by
    simp only [correlatedTemplateAt, Bool.false_eq_true, ite_false, forwardTemplateAt,
      dite_eq_left hs, dite_eq_left (show 3 ≤ 5 by decide), dite_eq_left room]
    rfl
  let U := ((Ax s → K) × K) × (Fin (h+1-(s*2-2)) → K)
  let N : SplitModel K U _ _
      (correlatedTemplateAt K 5 h .enhanced false (.multi s))
      (correlatedTemplateAt K 5 (h-1) .cone false (.multi s))
      (s*(h+1)+loss s) false :=
    ⟨M.left,M.right,hp ▸ M.parentOrbit,M.right_dim,by simp⟩
  let f : U ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (by
    rw [hn,Module.finrank_prod,Module.finrank_prod,finrank_coord,finrank_coord,finrank_self,nr]
    omega)
  refine ⟨N.place f,?_⟩
  have transport (d : ℕ) (hd : d = s+m) (room : s ≤ d)
      (g : (((Ax s → K) × K) × (Fin d → K)) ≃ₗ[K] H) :
      OrbitRelated (P.addCommon.enhancement (forwardDirections (show s ≤ s+m by omega)))
        ((P.addCommon.enhancement (forwardDirections room)).map (exteriorPower.map 4 g.toLinearMap)) := by
    subst d
    exact ⟨g,rfl⟩
  exact transport _ nr room f

set_option maxHeartbeats 1300000 in
/-- Replay the actual direct quintic enhanced split using a single shared
placement for the entire marked group. -/
theorem quartic_direct_signed_single [CharZero K] {s m a b α β r : ℕ} (size : 3 ≤ s)
    (offset el : ℤ) (child : MixedState) (right : RightSystem) :
    let h := s*2+(s+m)-3
    let bs : List BlockMultiplicity := [⟨.multi s,1⟩]
    let state : MixedState := ⟨5,h,a,b,bs,.enhanced,false,offset⟩
    let step : InternalStep := ⟨α,β,el⟩
    let R := s*(h+1)+loss s
    let z : BlockMultiplicity × Projection := (⟨.multi s,1⟩,⟨R,0,R,false⟩)
    state.correlatedSupported = true →
    state.projections = some [z] →
    step.checkCore state = some (child,right) →
    min (capacity 4 h) right.nominal ≤ min ((4+h).choose 4) (r+β) →
    (let V := ((Ax s → K) × K) × (Fin (s+m) → K)
     let Q := ((PairFamily.forward (K := K) (s := s) (by omega)).addCommon).enhancement
       (forwardDirections (show s ≤ s+m by omega))
     ∃ (T : Fin (a-α) → Submodule K V) (C : Fin (b-β) → Submodule K V) (Z : Fin α → Submodule K V),
       (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
         (∀ i, finrank K (Z i) = 5) ∧
         r ≤ finrank K ↥(Q ⊔ ((⨆ i, wedgePiece (T i) 3) ⊔ ⨆ i, wedgePiece (C i) 3) ⊔
           ⨆ i, powerPiece (Z i) 4)) →
    CorrelatedAchieves K child → CorrelatedAchieves K state := by
  intro h bs state step R z hs hp checked target witness left
  let V := Coord K (4+h)
  have hn : finrank K V = 4+h := finrank_coord K _
  have dim : finrank K V = s*2+(s+m)+1 := by rw [hn]; dsimp [h]; omega
  obtain ⟨M,e,he⟩ := forwardEnhanced_quartic_model (K := K) (H := V) size dim
  let MM (i : Fin [z].length) : SplitModel K V _ _
      (correlatedTemplateAt K 5 h .enhanced false ([z].get i).1.block)
      (correlatedTemplateAt K 5 (h-1) .cone false ([z].get i).1.block)
      ([z].get i).2.right ([z].get i).2.continues := by
    obtain rfl := single_index_zero z i
    exact M
  let G := ProjectionSlots [z]
  let : Nonempty G := single_copy_nonempty z rfl
  obtain ⟨T,C,B,dt,dc,db,rank⟩ := witness
  have rank' := quartic_mixed_transport e _ T C B rank
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := V) 5 (by dsimp [h] at hn; omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := V) 4 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := V) 3 (by omega)
  have hr : ∃ g : G → V ≃ₗ[K] V,
      ∃ (T : Fin (a-α) → Submodule K V) (C : Fin (b-β) → Submodule K V)
        (B : Fin α → Submodule K V),
      (∀ i, finrank K (T i) = 4) ∧ (∀ i, finrank K (C i) = 3) ∧
        (∀ i, finrank K (B i) = 5) ∧
        r ≤ finrank K ↥(orbitSum (fun j : G => (MM j.1).right) g ⊔
          ((⨆ i, wedgePiece (T i) 3) ⊔ (⨆ i, wedgePiece (C i) 3)) ⊔
          ⨆ i, powerPiece (B i) 4) := by
    refine ⟨fun _ => LinearEquiv.refl K V,_,_,_,
      fun i => (e.finrank_map_eq _).trans (dt i),
      fun i => (e.finrank_map_eq _).trans (dc i),
      fun i => (e.finrank_map_eq _).trans (db i),?_⟩
    have eq : (fun j : G => (MM j.1).right) = fun _ => M.right := by
      funext j
      rw [single_index_zero z j.1]
    rw [eq,orbitSum,iSup_const]
    change r ≤ finrank K ↥(M.right.map (exteriorPower.map 4 LinearMap.id) ⊔ _ ⊔ _)
    rw [exteriorPower.map_id,Submodule.map_id]
    rwa [he] at rank'
  obtain ⟨g,hg⟩ := direct_quartic_right_orbit_family (a := a) (b := b) (α := α) (β := β)
    (by omega) X Y Z hX hY hZ _ hr
  rw [hn] at hg
  exact InternalStep.sound_correlated_core (k := 3) (h := h) hn hs hp checked MM X Y Z hX hY hZ
    ⟨g,target.trans hg⟩ left

end
end BDD.GeneralDegree.CubicAlternative
