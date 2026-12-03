module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.TemplateTransport
import Mathlib.Tactic

/-! # Shared ordinary and labelled slots for an internal split -/

open Module exteriorPower exteriorPower.Hyperplane
open BDD.GeneralDegree.ExteriorOrbit

namespace BDD.GeneralDegree.SmallBlocks

open UnitTransfer

@[expose] public section

universe w
variable {K H : Type w} [Field K] [AddCommGroup H] [Module K H]

abbrev SplitSlots (a b α β : ℕ) (G : Type*) :=
  Fin α ⊕ Fin (a-α) ⊕ Fin β ⊕ Fin (b-β) ⊕ G

def splitSlots {V G : Type*} {a b α β : ℕ}
    (it : Fin α → V) (ot : Fin (a-α) → V) (ic : Fin β → V) (oc : Fin (b-β) → V)
    (marked : G → V) : SplitSlots a b α β G → V
  | .inl i => it i
  | .inr (.inl i) => ot i
  | .inr (.inr (.inl i)) => ic i
  | .inr (.inr (.inr (.inl i))) => oc i
  | .inr (.inr (.inr (.inr i))) => marked i

theorem orbitSum_splitSlots {p a b α β : ℕ} {G : Type*}
    (it ot ic oc : Submodule K (⋀[K]^p H)) (M : G → Submodule K (⋀[K]^p H))
    (g : SplitSlots a b α β G → H ≃ₗ[K] H) :
    orbitSum (splitSlots (fun _ => it) (fun _ => ot) (fun _ => ic) (fun _ => oc) M) g =
      (⨆ i, moved it (g (.inl i))) ⊔
      (⨆ i, moved ot (g (.inr (.inl i)))) ⊔
      (⨆ i, moved ic (g (.inr (.inr (.inl i))))) ⊔
      (⨆ i, moved oc (g (.inr (.inr (.inr (.inl i)))))) ⊔
      ⨆ i, moved (M i) (g (.inr (.inr (.inr (.inr i))))) := by
  simp only [orbitSum, iSup_sum, splitSlots]
  ac_rfl

variable [FiniteDimensional K H]

set_option maxHeartbeats 1200000
theorem split_left_witness {k a b α β target : ℕ} {G : Type*}
    {L : G → Submodule K (⋀[K]^(k+2) H)}
    (X Y : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (w : MixedOrbitWitness (k+1) α (a-α+β) target L) :
    ∃ g : SplitSlots a b α β G → H ≃ₗ[K] H,
      target ≤ finrank K ↥(orbitSum (splitSlots (fun _ => wedgePiece X (k+1))
        (fun _ => wedgePiece Y (k+1)) (fun _ => wedgePiece Y (k+1)) (fun _ => ⊥) L) g) := by
  obtain ⟨T,C,g,ht,hc,hr⟩ := w
  choose t ht' using fun i => exists_equiv_map_plane X (T i) (hX.trans (ht i).symm)
  choose c hc' using fun i => exists_equiv_map_plane Y (C i) (hY.trans (hc i).symm)
  let g' : SplitSlots a b α β G → H ≃ₗ[K] H :=
    splitSlots t (fun i => c (i.castAdd β)) (fun i => c (i.natAdd (a-α)))
      (fun _ => LinearEquiv.refl K H) g
  refine ⟨g', ?_⟩
  rw [orbitSum_splitSlots]
  have hT (i) : moved (wedgePiece X (k+1)) (t i) = wedgePiece (T i) (k+1) := by
    exact (RankCertificate.map_wedgePiece_equiv (t i) X (k+1)).trans
      (congrArg (fun U => wedgePiece U (k+1)) (ht' i))
  have hC (i) : moved (wedgePiece Y (k+1)) (c i) = wedgePiece (C i) (k+1) := by
    exact (RankCertificate.map_wedgePiece_equiv (c i) Y (k+1)).trans
      (congrArg (fun U => wedgePiece U (k+1)) (hc' i))
  have hbot : (⨆ _ : Fin (b-β), moved (⊥ : Submodule K (⋀[K]^(k+2) H))
      (LinearEquiv.refl K H)) = ⊥ :=
    iSup_eq_bot.mpr fun _ => Submodule.map_bot _
  change target ≤ finrank K ↥((⨆ i, moved (wedgePiece X (k+1)) (t i)) ⊔
    (⨆ i : Fin (a-α), moved (wedgePiece Y (k+1)) (c (i.castAdd β))) ⊔
    (⨆ i : Fin β, moved (wedgePiece Y (k+1)) (c (i.natAdd (a-α)))) ⊔
    (⨆ _ : Fin (b-β), moved (⊥ : Submodule K (⋀[K]^(k+2) H)) (LinearEquiv.refl K H)) ⊔
    orbitSum L g)
  let J := orbitSum L g
  let A := ⨆ i, wedgePiece (T i) (k+1)
  let B := ⨆ i : Fin (a-α), wedgePiece (C (i.castAdd β)) (k+1)
  let D := ⨆ i : Fin β, wedgePiece (C (i.natAdd (a-α))) (k+1)
  let E := ⨆ _ : Fin (b-β), moved (⊥ : Submodule K (⋀[K]^(k+2) H)) (LinearEquiv.refl K H)
  have e1 : (⨆ i, moved (wedgePiece X (k+1)) (t i)) = A := iSup_congr hT
  have e2 : (⨆ i : Fin (a-α), moved (wedgePiece Y (k+1)) (c (i.castAdd β))) = B :=
    iSup_congr fun i => hC (i.castAdd β)
  have e3 : (⨆ i : Fin β, moved (wedgePiece Y (k+1)) (c (i.natAdd (a-α)))) = D :=
    iSup_congr fun i => hC (i.natAdd (a-α))
  have e4 : (⨆ i, wedgePiece (C i) (k+1)) = B ⊔ D :=
    PureCone.iSup_partition (fun i => wedgePiece (C i) (k+1))
  have e5 : A ⊔ B ⊔ D ⊔ E ⊔ J = (A ⊔ ⨆ i, wedgePiece (C i) (k+1)) ⊔ J := by
    rw [show E = ⊥ from hbot, sup_bot_eq, e4]
    ac_rfl
  exact (congrArg (fun S : Submodule K (⋀[K]^(k+2) H) => target ≤ finrank K S)
    ((congrArg (· ⊔ J) (congrArg (· ⊔ E) (congrArg₂ (· ⊔ ·)
      (congrArg₂ (· ⊔ ·) e1 e2) e3))).trans e5)).mpr hr

inductive RightLabel | ot | it | oc | five | two deriving DecidableEq

instance : Fintype RightLabel :=
  ⟨{.ot,.it,.oc,.five,.two}, by intro i; cases i <;> simp⟩

def splitLabels (a b α β u v : ℕ) : List (RightLabel × ℕ) :=
  [(.ot,a-α),(.it,α),(.oc,b-β)] ++
    (if u = 0 then [] else [(.five,u)]) ++ (if v = 0 then [] else [(.two,v)])

def splitCount (a b α β u v : ℕ) : RightLabel → ℕ
  | .ot => a-α
  | .it => α
  | .oc => b-β
  | .five => u
  | .two => v

theorem rightMultiplicity_splitLabels (a b α β u v : ℕ) (i : RightLabel) :
    rightMultiplicity (splitLabels a b α β u v) i = splitCount a b α β u v i := by
  cases i <;> by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [splitLabels, rightMultiplicity, splitCount, hu, hv]

theorem split_right_witness [Infinite K] {k h a b α β u v : ℕ} {e el : ℤ}
    {P : Kind → Projection} (hd : finrank K H = k+1+h)
    (R : Kind → Submodule K (⋀[K]^(k+1) H)) (hR : ∀ j, finrank K (R j) = (P j).right)
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k) {tag : GroupTag} {dual : Bool}
    (checked : (routedRight ⟨k+2,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,el⟩ u v P).rect = true) :
    ∃ g : SplitSlots a b α β (Fin u ⊕ Fin v) → H ≃ₗ[K] H,
      min (capacity (k+1) h)
        (routedRight ⟨k+2,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,el⟩ u v P).nominal ≤
        finrank K ↥(orbitSum (splitSlots (fun _ => powerPiece X (k+1))
          (fun _ => wedgePiece Y k) (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
          (fun i => R (slotKind i))) g) := by
  let Q : RightLabel → Submodule K (⋀[K]^(k+1) H)
    | .ot => wedgePiece Y k
    | .it => powerPiece X (k+1)
    | .oc => wedgePiece Z k
    | .five => R .five
    | .two => R .two
  have h1 : finrank K (Q .ot) = tangentSize (k+1) h := by
    change finrank K (wedgePiece Y k) = _
    rw [finrank_wedgePiece, hY, Nat.choose_succ_self_right, Nat.choose_self, hd,
      Nat.add_sub_cancel_left]
    simp [tangentSize, add_comm, mul_comm]
  have h2 : finrank K (Q .it) = k+2 := by
    change finrank K (powerPiece X (k+1)) = _
    rw [finrank_powerPiece, hX, Nat.choose_succ_self_right]
  have h3 : finrank K (Q .oc) = h+1 := by
    change finrank K (wedgePiece Z k) = _
    rw [finrank_wedgePiece, hZ, Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), hd]
    simp
    omega
  have h4 : finrank K (Q .five) = (P .five).right := hR .five
  have h5 : finrank K (Q .two) = (P .two).right := hR .two
  let labels := splitLabels a b α β u v
  let right := routedRight ⟨k+2,h,a,b,blocks u v,tag,dual,e⟩ ⟨α,β,el⟩ u v P
  have hcap : (finrank K H).choose (k+1) = right.ambient := by
    rw [hd]
    exact (replayCapacity_eq _ _).symm
  have hp : (labels.map fun (i,c) => (c,finrank K (Q i))) = right.pieces := by
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
      simp [labels,right,splitLabels,routedRight,hu,hv,h1,h2,h3,h4,h5]
  obtain ⟨g,gr,hr⟩ := exists_orbit_witnesses_of_rect (Module.finBasis K H) Q Y hY labels β (e-el)
    (by rwa [hcap,hp])
  let f (i : RightLabel) (j : Fin (splitCount a b α β u v i)) :=
    g ⟨i, Fin.cast (rightMultiplicity_splitLabels a b α β u v i).symm j⟩
  let G : SplitSlots a b α β (Fin u ⊕ Fin v) → H ≃ₗ[K] H :=
    splitSlots (f .it) (f .ot) gr (f .oc) (Sum.elim (f .five) (f .two))
  have he : (labels.map fun (i,c) => c*finrank K (Q i)).sum+β = right.nominal := by
    rw [RightSystem.nominal, ← hp, List.map_map]
    rfl
  rw [he, hd] at hr
  refine ⟨G,hr.trans (Submodule.finrank_mono ?_)⟩
  apply sup_le
  · apply iSup_le
    rintro ⟨i,j⟩
    let z := Fin.cast (rightMultiplicity_splitLabels a b α β u v i) j
    have hz : f i z = g ⟨i,j⟩ := by simp [f,z]
    rw [← hz]
    cases i
    · exact le_iSup_of_le (.inr (.inl z)) le_rfl
    · exact le_iSup_of_le (.inl z) le_rfl
    · exact le_iSup_of_le (.inr (.inr (.inr (.inl z)))) le_rfl
    · exact le_iSup_of_le (.inr (.inr (.inr (.inr (.inl z))))) le_rfl
    · exact le_iSup_of_le (.inr (.inr (.inr (.inr (.inr z))))) le_rfl
  · apply iSup_le
    intro i
    exact le_iSup_of_le (.inr (.inr (.inl i))) le_rfl

end
end BDD.GeneralDegree.SmallBlocks
