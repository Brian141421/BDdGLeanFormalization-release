module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SquareTerminal
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.DualSplit
import Mathlib.Tactic

/-! # Actual rank semantics of labelled FIVE/TWO mixtures -/

open Module exteriorPower ExteriorSquare
namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

universe w
variable {K H V : Type w} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A finite ordered family of orbit slots, with one map of the whole piece
at every slot. The other two families are actual ordinary planes. -/
def MixedOrbitWitness {G : Type*} (p a b target : ℕ)
    (Q : G → Submodule K (⋀[K]^(p+1) H)) : Prop :=
  ∃ (T : Fin a → Submodule K H) (C : Fin b → Submodule K H) (g : G → H ≃ₗ[K] H),
    (∀ i, finrank K (T i) = p+1) ∧ (∀ i, finrank K (C i) = p) ∧
    target ≤ finrank K ↥(((⨆ i, wedgePiece (T i) p) ⊔
      (⨆ j, wedgePiece (C j) p)) ⊔ ExteriorOrbit.orbitSum Q g)

omit [FiniteDimensional K H] [FiniteDimensional K V] in
theorem MixedOrbitWitness.transport {G : Type*} {p a b target : ℕ}
    {Q : G → Submodule K (⋀[K]^(p+1) H)} (hw : MixedOrbitWitness p a b target Q)
    (e : H ≃ₗ[K] V) :
    MixedOrbitWitness p a b target (fun i => (Q i).map (exteriorPower.map (p+1) e.toLinearMap)) := by
  obtain ⟨T,C,g,hT,hC,hr⟩ := hw
  refine ⟨fun i => (T i).map e.toLinearMap,fun i => (C i).map e.toLinearMap,
    fun i => (e.symm.trans (g i)).trans e,
    fun i => (e.finrank_map_eq _).trans (hT i),fun i => (e.finrank_map_eq _).trans (hC i),?_⟩
  let U := ((⨆ i, wedgePiece (T i) p) ⊔ (⨆ i, wedgePiece (C i) p)) ⊔ ExteriorOrbit.orbitSum Q g
  have he := (UnitTransfer.extEquiv (p+1) e).finrank_map_eq U
  change finrank K (U.map (exteriorPower.map (p+1) e.toLinearMap)) = finrank K U at he
  have hm : U.map (exteriorPower.map (p+1) e.toLinearMap) =
      (((⨆ i, wedgePiece ((T i).map e.toLinearMap) p) ⊔
        (⨆ i, wedgePiece ((C i).map e.toLinearMap) p)) ⊔
        ExteriorOrbit.orbitSum (fun i => (Q i).map (exteriorPower.map (p+1) e.toLinearMap))
          (fun i => (e.symm.trans (g i)).trans e)) := by
    dsimp only [U]
    rw [Submodule.map_sup,Submodule.map_sup,Submodule.map_iSup,Submodule.map_iSup,
      ExteriorOrbit.orbitSum_map]
    congr 2 <;> exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv e _ p
  exact hr.trans_eq (he.symm.trans (congrArg (fun S : Submodule K (⋀[K]^(p+1) V) => finrank K S) hm))

def SupportedStage (q h : ℕ) (tag : GroupTag) (dual : Bool) : Prop :=
  (q = 4 ∧ 6 ≤ h ∧ tag = .enhanced ∧ dual = false) ∨
  (q = 4 ∧ 5 ≤ h ∧ tag = .cone ∧ dual = false) ∨
  (8 ≤ q ∧ h = 3 ∧ tag = .tangent ∧ dual = true) ∨
  (8 ≤ q ∧ h = 2 ∧ tag = .cone ∧ dual = true)

def slotKind {u v : ℕ} : Fin u ⊕ Fin v → Kind := Sum.elim (fun _ => .five) (fun _ => .two)

noncomputable def placePiece {p n : ℕ} (Q : Submodule K (⋀[K]^p H)) (h : finrank K H = n) :
    Submodule K (⋀[K]^p (Coord K n)) :=
  Q.map (exteriorPower.map p (LinearEquiv.ofFinrankEq H (Coord K n) (h.trans (finrank_coord K n).symm)).toLinearMap)

noncomputable def enhancedTemplate (K : Type*) [Field K] (h : ℕ) (hh : 6 ≤ h) :
    Kind → Submodule K (⋀[K]^4 (Coord K (4+h)))
  | .five => placePiece (Five.extended K (h-4)).enhanced (by
      rw [Module.finrank_prod,Module.finrank_self,(Five.extended K (h-4)).ambient]
      omega)
  | .two => placePiece (Two.extended K (h-6)).enhanced (by
      rw [Module.finrank_prod,Module.finrank_self,(Two.extended K (h-6)).ambient]
      omega)

noncomputable def coneTemplate (K : Type*) [Field K] (h : ℕ) :
    Kind → Submodule K (⋀[K]^4 (Coord K (4+h)))
  | .five => ⨆ i, wedgePiece ((fivePlane K i).map (includeCoordinates K 7 (4+h))) 3
  | .two => ⨆ i, wedgePiece ((twoPlane K i).map (includeCoordinates K 9 (4+h))) 3

noncomputable def dualTangentTemplate (K : Type*) [Field K] (q : ℕ) :
    Kind → Submodule K (⋀[K]^(q-1+1) (Coord K (q+3)))
  | .five => placePiece
      (⨆ i, wedgePiece ((fivePlane K i).map (includeCoordinates K 7 (q+3))).dualAnnihilator (q-1))
      (by rw [Subspace.dual_finrank_eq,finrank_coord])
  | .two => placePiece
      (⨆ i, wedgePiece ((twoPlane K i).map (includeCoordinates K 9 (q+3))).dualAnnihilator (q-1))
      (by rw [Subspace.dual_finrank_eq,finrank_coord])

noncomputable def dualConeTemplate (K : Type*) [Field K] (q : ℕ) :
    Kind → Submodule K (⋀[K]^(q-1+1) (Coord K (q+2)))
  | .five => placePiece (fiveDualCone (q-1) (includeCoordinates K 7 (q+2)))
      (by rw [Subspace.dual_finrank_eq,finrank_coord])
  | .two => placePiece (twoDualCone (q-1) (includeCoordinates K 9 (q+2)))
      (by rw [Subspace.dual_finrank_eq,finrank_coord])

noncomputable def templateAt (K : Type*) [Field K] (q h : ℕ) (tag : GroupTag) (dual : Bool)
    (k : Kind) : Submodule K (⋀[K]^(q-1+1) (Coord K (q+h))) :=
  if H : q=4 ∧ 6 ≤ h ∧ tag=.enhanced ∧ dual=false then
    H.1.symm ▸ enhancedTemplate K h H.2.1 k
  else if H : q=4 ∧ 5 ≤ h ∧ tag=.cone ∧ dual=false then
    H.1.symm ▸ coneTemplate K h k
  else if H : 8 ≤ q ∧ h=3 ∧ tag=.tangent ∧ dual=true then
    H.2.1.symm ▸ dualTangentTemplate K q k
  else if H : 8 ≤ q ∧ h=2 ∧ tag=.cone ∧ dual=true then
    H.2.1.symm ▸ dualConeTemplate K q k
  else ⊥

def SmallAchieves (K : Type*) [Field K] (s : MixedState) : Prop :=
  ∃ u v ps, s.blocks = blocks u v ∧ s.projections = some ps ∧ s.validBudget ps = true ∧
    ((u=0 ∧ v=0) ∨ SupportedStage s.degree s.height s.tag s.dual) ∧
    MixedOrbitWitness (s.degree-1) s.tangents s.cones
      (min (capacity s.degree s.height) (nominal s ps))
      (fun j : Fin u ⊕ Fin v => templateAt K s.degree s.height s.tag s.dual (slotKind j))

private theorem empty_orbit {K : Type*} [Field K] {n p : ℕ}
    (Q : Fin 0 ⊕ Fin 0 → Submodule K (⋀[K]^p (Coord K n)))
    (g : Fin 0 ⊕ Fin 0 → Coord K n ≃ₗ[K] Coord K n) : ExteriorOrbit.orbitSum Q g = ⊥ := by
  apply iSup_eq_bot.mpr
  rintro (i|i) <;> exact i.elim0

theorem smallAchieves_iff_ordinary (K : Type*) [Field K] {s : MixedState}
    (hb : s.blocks = []) (hv : s.validBudget [] = true) :
    SmallAchieves K s ↔ OrdinaryAchieves K s := by
  have hp : s.projections = some [] := by simp [MixedState.projections,hb]
  have hq := (budget_facts hv).1
  have hidx : s.degree-1+1 = s.degree := Nat.sub_add_cancel (by omega)
  have ord := ordinaryMixedRank_succ_iff (K := K) (H := Coord K (s.degree+s.height))
    (k := s.degree-1) (a := s.tangents) (b := s.cones)
    (R := min (capacity s.degree s.height)
      (s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1)))
  let R := min (capacity s.degree s.height)
    (s.tangents*tangentSize s.degree s.height+s.cones*(s.height+1))
  have he := congrArg
    (fun q => OrdinaryMixedRank K (Coord K (s.degree+s.height)) q s.tangents s.cones R) hidx.symm
  change SmallAchieves K s ↔ s.blocks = [] ∧ OrdinaryMixedRank K
    (Coord K (s.degree+s.height)) s.degree s.tangents s.cones R
  rw [he,ord,hb]
  simp only [true_and,eq_self]
  constructor
  · rintro ⟨u,v,ps,hl,hp',_,_,T,C,g,hT,hC,hr⟩
    have he : blocks u v = blocks 0 0 := hl.symm.trans (by simpa [blocks] using hb)
    obtain ⟨rfl,rfl⟩ := blocks_injective he
    have hps : ps=[] := Option.some.inj (hp'.symm.trans hp)
    subst ps
    let Q : Fin 0 ⊕ Fin 0 → Submodule K (⋀[K]^(s.degree-1+1) (Coord K (s.degree+s.height))) :=
      fun j => templateAt K s.degree s.height s.tag s.dual (slotKind j)
    change min (capacity s.degree s.height) (nominal s []) ≤
      finrank K ↥(((⨆ i, wedgePiece (T i) (s.degree-1)) ⊔
        (⨆ i, wedgePiece (C i) (s.degree-1))) ⊔ ExteriorOrbit.orbitSum Q g) at hr
    rw [empty_orbit Q g,sup_bot_eq] at hr
    exact ⟨T,C,hT,hC,by simpa only [nominal,List.map_nil,List.sum_nil,Nat.add_zero] using hr⟩
  · rintro ⟨T,C,hT,hC,hr⟩
    let g : Fin 0 ⊕ Fin 0 → Coord K (s.degree+s.height) ≃ₗ[K] Coord K (s.degree+s.height) :=
      Sum.elim Fin.elim0 Fin.elim0
    refine ⟨0,0,[],by simpa [blocks] using hb,hp,hv,.inl ⟨rfl,rfl⟩,T,C,g,hT,hC,?_⟩
    let Q : Fin 0 ⊕ Fin 0 → Submodule K (⋀[K]^(s.degree-1+1) (Coord K (s.degree+s.height))) :=
      fun j => templateAt K s.degree s.height s.tag s.dual (slotKind j)
    change min (capacity s.degree s.height) (nominal s []) ≤
      finrank K ↥(((⨆ i, wedgePiece (T i) (s.degree-1)) ⊔
        (⨆ i, wedgePiece (C i) (s.degree-1))) ⊔ ExteriorOrbit.orbitSum Q g)
    rw [empty_orbit Q g,sup_bot_eq]
    simpa only [nominal,List.map_nil,List.sum_nil,Nat.add_zero] using hr

end
end BDD.GeneralDegree.SmallBlocks

namespace BDD.GeneralDegree
open Module exteriorPower ExteriorSquare SmallBlocks

/-- Accepted FIVE/TWO grouped-square terminals satisfy the same concrete
rank predicate as the supported mixed specialization states. -/
public theorem Terminal.groupedSquare_five_two_achieves {K : Type*} [Field K] [CharZero K]
    {s : MixedState} {allocation : List ℕ} {u v : ℕ}
    (hq : 8 ≤ s.degree) (hb : s.blocks = blocks u v)
    (hc : Terminal.check s (.groupedSquare allocation) = true) : SmallAchieves K s := by
  obtain ⟨q',h,a,b,groups,tag,dual,offset⟩ := s
  obtain ⟨ps,hps,hv,_,hd,hh,htag,_,_,_⟩ := groupedSquare_facts hb hc
  change h = 2 at hh
  change tag = .cone at htag
  change dual = true at hd
  subst h tag dual
  let s : MixedState := ⟨q',2,a,b,groups,.cone,true,offset⟩
  obtain ⟨T,C,g₅,g₂,hT,hC,hfill⟩ :=
    Terminal.groupedSquare_five_two_fills (K := K) hq hb hc
  let q := s.degree
  let H := Coord K (q+2)
  let Q : Fin u ⊕ Fin v → Submodule K (⋀[K]^(q-1+1) (Dual K H)) :=
    Sum.elim (fun _ => fiveDualCone (q-1) (includeCoordinates K 7 (q+2)))
      (fun _ => twoDualCone (q-1) (includeCoordinates K 9 (q+2)))
  let target := min (capacity s.degree s.height) (nominal s ps)
  have hw : MixedOrbitWitness (q-1) s.tangents s.cones target Q := by
    refine ⟨T,C,Sum.elim g₅ g₂,hT,hC,?_⟩
    rw [ExteriorOrbit.orbitSum,iSup_sum]
    simp only [Q,Sum.elim_inl,Sum.elim_inr]
    have hfill' : ((⨆ i, wedgePiece (T i) (q-1)) ⊔ (⨆ j, wedgePiece (C j) (q-1))) ⊔
        ((⨆ i, (fiveDualCone (q-1) (includeCoordinates K 7 (q+2))).map
          (exteriorPower.map (q-1+1) (g₅ i).toLinearMap)) ⊔
         (⨆ i, (twoDualCone (q-1) (includeCoordinates K 9 (q+2))).map
          (exteriorPower.map (q-1+1) (g₂ i).toLinearMap))) = ⊤ := by
      simpa only [ExteriorOrbit.orbitSum,sup_assoc] using hfill
    let U : Submodule K (⋀[K]^(q-1+1) (Dual K H)) :=
      ((⨆ i, wedgePiece (T i) (q-1)) ⊔ (⨆ j, wedgePiece (C j) (q-1))) ⊔
        ((⨆ i, (fiveDualCone (q-1) (includeCoordinates K 7 (q+2))).map
          (exteriorPower.map (q-1+1) (g₅ i).toLinearMap)) ⊔
         (⨆ i, (twoDualCone (q-1) (includeCoordinates K 9 (q+2))).map
          (exteriorPower.map (q-1+1) (g₂ i).toLinearMap)))
    change target ≤ finrank K U
    have he : U=⊤ := hfill'
    rw [he,finrank_top,exteriorPower.finrank_eq,Subspace.dual_finrank_eq,finrank_coord]
    change target ≤ (q+2).choose (q-1+1)
    rw [Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 8) (show 8 ≤ q from hq))]
    exact min_le_left ..
  let e : Dual K H ≃ₗ[K] Coord K (q+2) :=
    LinearEquiv.ofFinrankEq _ _ (Subspace.dual_finrank_eq (K := K) (V := H))
  have htransport := hw.transport e
  have he : (fun i => (Q i).map (exteriorPower.map (q-1+1) e.toLinearMap)) =
      fun i => dualConeTemplate K q (slotKind i) := by
    funext i
    cases i <;> rfl
  rw [he] at htransport
  refine ⟨u,v,ps,hb,hps,hv,.inr (.inr (.inr (.inr ⟨hq,rfl,rfl,rfl⟩))),?_⟩
  have hq' : 8 ≤ q' := hq
  simpa [s,q,templateAt,hq',show (2:ℕ) ≠ 3 by decide] using htransport

end BDD.GeneralDegree
