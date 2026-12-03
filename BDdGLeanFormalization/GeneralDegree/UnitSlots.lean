module

public import BDdGLeanFormalization.GeneralDegree.UnitSplitModel
public import BDdGLeanFormalization.GeneralDegree.UnitWitness
public import BDdGLeanFormalization.GeneralDegree.UnitSoundnessChecks
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype

/-! # Shared slot families for internal unit splits -/

open Module exteriorPower exteriorPower.Hyperplane BDD.GeneralDegree.ExteriorOrbit
open PolynomialRank.Families

namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  [FiniteDimensional K H]

omit [CharZero K] in
/-- A fixed reference plane of any available dimension. -/
theorem plane_of_dimension (d : ℕ) (hd : d ≤ finrank K H) :
    ∃ W : Submodule K H, finrank K W = d := by
  let b := Module.finBasis K H
  let f : Fin d → H := fun i => b (i.castLE hd)
  exact ⟨Submodule.span K (Set.range f),
    (finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective hd))).trans
      (Fintype.card_fin d)⟩

abbrev InternalSlots (a b m α β : ℕ) :=
  Fin α ⊕ Fin (a-α) ⊕ Fin β ⊕ Fin (b-β) ⊕ Fin m

def internalSlots {V : Type*} {a b m α β : ℕ}
    (it : Fin α → V) (ot : Fin (a-α) → V) (ic : Fin β → V) (oc : Fin (b-β) → V)
    (u : Fin m → V) : InternalSlots a b m α β → V
  | .inl i => it i
  | .inr (.inl i) => ot i
  | .inr (.inr (.inl i)) => ic i
  | .inr (.inr (.inr (.inl i))) => oc i
  | .inr (.inr (.inr (.inr i))) => u i

omit [CharZero K] [FiniteDimensional K H] in
theorem orbitSum_internalSlots {p a b m α β : ℕ}
    (it ot ic oc u : Submodule K (⋀[K]^p H))
    (g : InternalSlots a b m α β → H ≃ₗ[K] H) :
    orbitSum (internalSlots (fun _ => it) (fun _ => ot) (fun _ => ic) (fun _ => oc)
      (fun _ => u)) g =
      (⨆ i, moved it (g (.inl i))) ⊔
      (⨆ i, moved ot (g (.inr (.inl i)))) ⊔
      (⨆ i, moved ic (g (.inr (.inr (.inl i))))) ⊔
      (⨆ i, moved oc (g (.inr (.inr (.inr (.inl i)))))) ⊔
      ⨆ i, moved u (g (.inr (.inr (.inr (.inr i))))) := by
  simp only [orbitSum, iSup_sum, internalSlots]
  ac_rfl

omit [CharZero K] in
theorem orbitSum_internalLeft_of_slots {k a b m m' α β l : ℕ}
    (U : Submodule K (⋀[K]^(k+2) H))
    (hu : m' = m ∨ m' = 0 ∧ U = ⊥)
    (X Y : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (w : Witness (k+1) α (a-α+β) m' l U) :
    ∃ g : InternalSlots a b m α β → H ≃ₗ[K] H,
      l ≤ finrank K ↥(orbitSum (internalSlots (fun _ => wedgePiece X (k+1))
        (fun _ => wedgePiece Y (k+1)) (fun _ => wedgePiece Y (k+1)) (fun _ => ⊥)
        (fun _ => U)) g) := by
  obtain ⟨T,C,g,ht,hc,hr⟩ := w
  choose t ht' using fun i => exists_equiv_map_plane X (T i) (hX.trans (ht i).symm)
  choose c hc' using fun i => exists_equiv_map_plane Y (C i) (hY.trans (hc i).symm)
  let u : Fin m → H ≃ₗ[K] H := fun i =>
    if he : m' = m then g (Fin.cast he.symm i)
    else LinearEquiv.refl K H
  let G : InternalSlots a b m α β → H ≃ₗ[K] H :=
    internalSlots t (fun i => c (i.castAdd β)) (fun i => c (i.natAdd (a-α)))
      (fun _ => LinearEquiv.refl K H) u
  refine ⟨G, ?_⟩
  have hU : (⨆ i : Fin m, moved U (u i)) = orbitSum (fun _ => U) g := by
    rcases hu with hm | ⟨_,hbot⟩
    · subst m'
      simp only [u, Fin.cast_eq_self, dite_true, orbitSum, moved]
    · simp [hbot, orbitSum]
  rw [orbitSum_internalSlots]
  have he : (⨆ i, moved (wedgePiece X (k+1)) (t i)) = ⨆ i, wedgePiece (T i) (k+1) := by
    simp only [moved, RankCertificate.map_wedgePiece_equiv, ht']
  have hcl (i) : moved (wedgePiece Y (k+1)) (c i) = wedgePiece (C i) (k+1) := by
    exact (RankCertificate.map_wedgePiece_equiv (c i) Y (k+1)).trans
      (congrArg (fun Z => wedgePiece Z (k+1)) (hc' i))
  change l ≤ finrank K ↥((⨆ i, moved (wedgePiece X (k+1)) (t i)) ⊔
    (⨆ i : Fin (a-α), moved (wedgePiece Y (k+1)) (c (i.castAdd β))) ⊔
    (⨆ i : Fin β, moved (wedgePiece Y (k+1)) (c (i.natAdd (a-α)))) ⊔
    (⨆ _ : Fin (b-β), moved (⊥ : Submodule K (⋀[K]^(k+2) H)) (LinearEquiv.refl K H)) ⊔
    ⨆ i, moved U (u i))
  rw [he, hU]
  have hcz : (⨆ _ : Fin (b-β), moved (⊥ : Submodule K (⋀[K]^(k+2) H))
      (LinearEquiv.refl K H)) = ⊥ := by simp
  rw [hcz,sup_bot_eq]
  rw [iSup_congr (fun i : Fin (a-α) => hcl (i.castAdd β)),
    iSup_congr (fun i : Fin β => hcl (i.natAdd (a-α))), sup_assoc (⨆ i, wedgePiece (T i) (k+1)),
    ← PureCone.iSup_partition (fun i => wedgePiece (C i) (k+1))]
  exact hr

theorem orbitSum_internalLeft {k h a b m α β l : ℕ} {tag : GroupTag}
    (M : UnitSplitModel K H k h tag)
    (X Y : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (w : Witness (k+1) α (a-α+β) (continuingUnits m tag) l M.left) :
    ∃ g : InternalSlots a b m α β → H ≃ₗ[K] H,
      l ≤ finrank K ↥(orbitSum (internalSlots (fun _ => wedgePiece X (k+1))
        (fun _ => wedgePiece Y (k+1)) (fun _ => wedgePiece Y (k+1)) (fun _ => ⊥)
        (fun _ => M.left)) g) := by
  apply orbitSum_internalLeft_of_slots M.left _ X Y hX hY w
  by_cases ht : tag = .tangent
  · exact Or.inl (ite_eq_left ht)
  · exact Or.inr ⟨ite_eq_right ht,M.leftZero ht⟩

inductive RectLabel | ot | it | oc | unit deriving DecidableEq

instance : Fintype RectLabel :=
  ⟨{.ot,.it,.oc,.unit}, by intro i; cases i <;> simp⟩

def rectLabels (a b m α β : ℕ) : List (RectLabel × ℕ) :=
  [(.ot,a-α),(.it,α),(.oc,b-β)] ++ if m = 0 then [] else [(.unit,m)]

def rectCount (a b m α β : ℕ) : RectLabel → ℕ
  | .ot => a-α
  | .it => α
  | .oc => b-β
  | .unit => m

theorem rightMultiplicity_rectLabels (a b m α β : ℕ) (i : RectLabel) :
    rightMultiplicity (rectLabels a b m α β) i = rectCount a b m α β i := by
  cases i <;> by_cases hm : m = 0 <;> simp [rectLabels, rightMultiplicity, rectCount, hm]

/-- Right system with an explicit dimension for each correlated unit. -/
def unitRightFor (q h a b m α β p : ℕ) (e : ℤ) : RightSystem :=
  ⟨replayCapacity (q-1) h,[(a-α,tangentSize (q-1) h),(α,q),(b-β,h+1)] ++
    (if m = 0 then [] else [(m,p)]),β,e⟩

set_option maxHeartbeats 1200000 in
theorem orbitSum_internalRight_of_slots {k h a b m α β p : ℕ} {er : ℤ}
    (hd : finrank K H = k+1+h) (U : Submodule K (⋀[K]^(k+1) H)) (hU : finrank K U = p)
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (checked : (unitRightFor (k+2) h a b m α β p er).rect = true) :
    ∃ g : InternalSlots a b m α β → H ≃ₗ[K] H,
      min (capacity (k+1) h) (unitRightFor (k+2) h a b m α β p er).nominal ≤
        finrank K ↥(orbitSum (internalSlots (fun _ => powerPiece X (k+1))
          (fun _ => wedgePiece Y k) (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
          (fun _ => U)) g) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let Q : RectLabel → Submodule K (⋀[K]^(k+1) H)
    | .ot => wedgePiece Y k
    | .it => powerPiece X (k+1)
    | .oc => wedgePiece Z k
    | .unit => U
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
  have h4 : finrank K (Q .unit) = p := hU
  let labels := rectLabels a b m α β
  let right := unitRightFor (k+2) h a b m α β p er
  have hcap : (finrank K H).choose (k+1) = right.ambient := by rw [hd]; exact (replayCapacity_eq _ _).symm
  have hp : (labels.map fun (i,c) => (c,finrank K (Q i))) = right.pieces := by
    by_cases hm : m = 0 <;> simp [labels,right,rectLabels,unitRightFor,hm,h1,h2,h3,h4]
  obtain ⟨g,gr,hr⟩ := exists_orbit_witnesses_of_rect (Module.finBasis K H) Q Y hY labels β er
    (by rwa [hcap,hp])
  let f (i : RectLabel) (j : Fin (rectCount a b m α β i)) :=
    g ⟨i, Fin.cast (rightMultiplicity_rectLabels a b m α β i).symm j⟩
  let G : InternalSlots a b m α β → H ≃ₗ[K] H :=
    internalSlots (f .it) (f .ot) gr (f .oc) (f .unit)
  have he : (labels.map fun (i,c) => c*finrank K (Q i)).sum+β = right.nominal := by
    rw [RightSystem.nominal, ← hp, List.map_map]
    rfl
  rw [he, hd] at hr
  refine ⟨G,hr.trans (Submodule.finrank_mono ?_)⟩
  apply sup_le
  · apply iSup_le
    rintro ⟨i,j⟩
    let v := Fin.cast (rightMultiplicity_rectLabels a b m α β i) j
    have hv : f i v = g ⟨i,j⟩ := by simp [f,v]
    rw [orbitSum_internalSlots]
    rw [← hv]
    cases i
    · exact (le_iSup (fun j => moved (wedgePiece Y k) (f .ot j)) v).trans
        (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    · exact (le_iSup (fun j => moved (powerPiece X (k+1)) (f .it j)) v).trans
        (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    · exact (le_iSup (fun j => moved (wedgePiece Z k) (f .oc j)) v).trans
        (le_sup_right.trans le_sup_left)
    · exact (le_iSup (fun j => moved U (f .unit j)) v).trans le_sup_right
  · apply iSup_le
    intro i
    rw [orbitSum_internalSlots]
    exact (le_iSup (fun j => moved (powerPiece Y (k+1)) (gr j)) i).trans
      (le_sup_right.trans (le_sup_left.trans le_sup_left))


theorem orbitSum_internalRight {k h a b m α β : ℕ} {tag : GroupTag} {er : ℤ}
    (hd : finrank K H = k+1+h) (M : UnitSplitModel K H k h tag)
    (X Y Z : Submodule K H) (hX : finrank K X = k+2) (hY : finrank K Y = k+1)
    (hZ : finrank K Z = k)
    (checked : (removalRight (k+2) h a b m α β tag er).rect = true) :
    ∃ g : InternalSlots a b m α β → H ≃ₗ[K] H,
      min (capacity (k+1) h) (removalRight (k+2) h a b m α β tag er).nominal ≤
        finrank K ↥(orbitSum (internalSlots (fun _ => powerPiece X (k+1))
          (fun _ => wedgePiece Y k) (fun _ => powerPiece Y (k+1)) (fun _ => wedgePiece Z k)
          (fun _ => M.right)) g) :=
  orbitSum_internalRight_of_slots hd M.right M.rightRank X Y Z hX hY hZ checked

end
end BDD.GeneralDegree.UnitTransfer
