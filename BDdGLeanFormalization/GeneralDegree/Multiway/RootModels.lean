module

public import BDdGLeanFormalization.GeneralDegree.Multiway.DualPlacement
public import BDdGLeanFormalization.GeneralDegree.Multiway.SupportFacts
import Mathlib.Tactic

/-! A single actual root tuple realizes both canonical child orbits. -/

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.Multiway

open UnitTransfer FixedRectangular SmallBlocks

@[expose] public section

universe u
variable {K X Y V : Type u} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem root_model {s t c j p : ℕ}
    (S : RankedTuple K X s (t+1) (c+1)) (T : RankedTuple K Y s c (t+2))
    (P : PairFamily S) (e : Y ≃ₗ[K] Dual K X)
    (he : ∀ i, (T.planes i).map e.toLinearMap = (S.planes i).dualAnnihilator)
    (hd : t ≤ j) (hc : c+1 ≤ p+1)
    (v : Fin s → Fin (p+1-(c+1)) → K) (hv : Function.Injective v)
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K)
    (hdim : (j+2)+(p+1) = finrank K V) :
    ∃ B : RootBlock K V j s,
      OrbitRelated (PureCone.leftTrace B.piece)
        (P.enhancedTemplate (q := j+3) (h := p) (by omega) hc v) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hdim).toLinearMap)
        (T.tangentTemplate (q := p+1) (h := j+2) hc (by omega)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  let b := p+1-(c+1)
  let E := (S.common a).withComplement b
  let F := (T.common b).withComplement a
  have hn : finrank K (Coordinates K X a × (Fin b → K)) = t+a+3+p := by
    rw [E.ambient]
    omega
  have hF : finrank K (Coordinates K Y b × (Fin a → K)) = p+1+(t+a+2) := by
    rw [F.ambient]
    omega
  rw [P.enhanced_normal_form _ _ _ (show a = t+a+3-(t+1+2) by omega) (by omega) hn]
  rw [T.tangent_normal_form _ _ (show b = p+1-(c+1) from rfl)
    (show a = t+a+2-(t+2) by omega) (show p = c+b by omega) rfl hF]
  have make {k : ℕ} (A : RankedTuple K (Coordinates K X a) s k (c+1))
      (Q : PairFamily A) (hk : k = t+a+1)
      (hP : ∀ i, (F.planes i).map (productPairing e a b).toLinearMap =
        ((A.withComplement b).planes i).dualAnnihilator) :
      ∃ B : RootBlock K V (t+a) s,
        OrbitRelated (PureCone.leftTrace B.piece)
          (placeDegree (Q.enhancement v) (by omega) hn) ∧
        OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hdim).toLinearMap)
          (SmallBlocks.placePiece (⨆ i, wedgePiece (F.planes i) p) hF) := by
    subst k
    let g : (Coordinates K X a × (Fin b → K)) ≃ₗ[K] V :=
      LinearEquiv.ofFinrankEq _ _ (by omega)
    let B := (A.withComplement b).rootBlock (fun i => (0,v i)) g
    refine ⟨B,?_,?_⟩
    · change OrbitRelated (PureCone.leftTrace ((A.withComplement b).rootBlock (fun i => (0,v i)) g).piece) _
      rw [Q.rootBlock_left v hv g]
      exact (OrbitRelated.symm ⟨g,rfl⟩).trans (placePiece_related _ hn)
    · refine ((A.withComplement b).rootBlock_right_dual (fun i => (0,v i)) g vol hdim).symm.trans ?_
      refine (OrbitRelated.symm ⟨productPairing e a b, ?_⟩).trans (placePiece_related _ hF)
      rw [Submodule.map_iSup]
      exact iSup_congr fun i => (RankCertificate.map_wedgePiece_equiv _ _ _).trans
        (congrArg (fun W => wedgePiece W p) (hP i))
  exact make (S.common a) (P.common a) (by omega) (productPairing_planes S T e he a b)


theorem root_model_of_pairing {s t c td tc j p : ℕ}
    (S : RankedTuple K X s t c) (T : RankedTuple K Y s td tc)
    (P : PairFamily S) (e : Y ≃ₗ[K] Dual K X)
    (he : ∀ i, (T.planes i).map e.toLinearMap = (S.planes i).dualAnnihilator)
    (hec : td+1 = c) (het : tc = t+1) (ht : 1 ≤ t)
    (hd : t+2 ≤ j+3) (hc : c ≤ p+1)
    (v : Fin s → Fin (p+1-c) → K) (hv : Function.Injective v)
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K)
    (hdim : (j+2)+(p+1) = finrank K V) :
    ∃ B : RootBlock K V j s,
      OrbitRelated (PureCone.leftTrace B.piece)
        (P.enhancedTemplate (q := j+3) (h := p) hd hc v) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hdim).toLinearMap)
        (T.tangentTemplate (q := p+1) (h := j+2) (by omega) (by omega)) := by
  subst c tc
  obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
  exact root_model S T P e he (by omega) hc v hv vol hdim

set_option maxHeartbeats 1500000 in
theorem multi_root_model (K : Type u) [Field K] [CharZero K] {V : Type u}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {j p : ℕ} {label : LocalBlock} (hm : label.multiway = true) (hv : label.valid = true)
    (hq : label.shape.degree+1 ≤ j+3) (hh : label.shape.height+1 ≤ p+1)
    (hr : MotionRoom .enhanced p label)
    (vol : (⋀[K]^(finrank K V) V) ≃ₗ[K] K)
    (hdim : (j+2)+(p+1) = finrank K V) :
    ∃ B : RootBlock K V j label.shape.planes,
      OrbitRelated (PureCone.leftTrace B.piece)
        (correlatedTemplateAt K (j+3) p .enhanced false label) ∧
      OrbitRelated ((PureCone.rightTrace B.piece).map (complementDuality vol hdim).toLinearMap)
        (correlatedTemplateAt K (p+1) (j+2) .tangent true label) := by
  cases label <;> try contradiction
  case multi m =>
    have hs : 3 ≤ m := of_decide_eq_true hv
    have hq' : 3 ≤ j+3 := by omega
    have hh' : m*2-2+1 ≤ p+1 := by simpa only [LocalBlock.shape,Nat.mul_comm 2 m] using hh
    have hroom := hr rfl
    have hm' : m ≤ p+1-(m*2-2) := by omega
    have hd : (m*2-3)+1 ≤ p+1 := by omega
    have hc : 2 ≤ j+2 := by omega
    let F := forwardTuple K (by omega : 1 ≤ m)
    let R := reverseTuple K (by omega : 2 ≤ m)
    simpa [correlatedTemplateAt,forwardTemplateAt,reverseTemplateAt,hs,hm',hd,hc,
      LocalBlock.shape,F,R] using root_model_of_pairing F R (PairFamily.forward (by omega : 1 ≤ m))
        (dualCoordinates K m).symm (forward_reverse_pairing (by omega : 2 ≤ m))
        (by omega) (by decide) (by decide) hq' (by omega)
        (forwardDirections hm') (forwardDirections_injective hm') vol hdim
  case reverseMulti m =>
    have hs : 3 ≤ m := of_decide_eq_true hv
    have hq' : m*2-2+1 ≤ j+3 := by simpa only [LocalBlock.shape,Nat.mul_comm 2 m] using hq
    have hh' : 2+1 ≤ p+1 := hh
    have hm' : 0 < p+1-2 := by omega
    have hp : 1 < p := by omega
    have hp' : 1 ≤ p := by omega
    have hd : (m*2-3)+2 ≤ j+3 := by omega
    have hc : m*2-2 ≤ j+2 := by omega
    let F := forwardTuple K (by omega : 1 ≤ m)
    let R := reverseTuple K (by omega : 2 ≤ m)
    simpa [correlatedTemplateAt,forwardTemplateAt,reverseTemplateAt,hs,hm',hd,hc,hp,hp',
      LocalBlock.shape,F,R] using root_model_of_pairing R F (PairFamily.reverse (by omega : 2 ≤ m))
        (dualCoordinates K m).symm (reverse_forward_pairing (by omega : 2 ≤ m))
        (by decide) (by omega) (by omega) hd (by omega)
        (reverseDirections hm') (reverseDirections_injective hm') vol hdim

end
end BDD.GeneralDegree.Multiway
