module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.GroupedOrbits
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.ReplayFacts
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Templates
import Mathlib.Tactic

/-! Read the original allocation in its stored order and keep labelled copies attached. -/

namespace BDD.GeneralDegree.FixedRectangular

@[expose] public section

def countLabel (bs : List BlockMultiplicity) (b : LocalBlock) : ℕ :=
  (bs.map fun x => if x.block = b then x.count else 0).sum

abbrev SlotsOf (bs : List BlockMultiplicity) (b : LocalBlock) :=
  {z : BlockSlots bs // (bs.get z.1).block = b}

theorem card_slotsOf (bs : List BlockMultiplicity) (b : LocalBlock) :
    Fintype.card (SlotsOf bs b) = countLabel bs b := by
  let c (i : Fin bs.length) := (bs.get i).count
  let p (i : Fin bs.length) := (bs.get i).block = b
  rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun i => Fin (c i)) p), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp [p]) c, Finset.sum_filter,
    ← List.sum_ofFn]
  unfold countLabel
  exact congrArg List.sum (List.ofFn_getElem_eq_map bs (fun x => if x.block = b then x.count else 0))

def layerLoad (bs : List BlockMultiplicity) : ℕ :=
  (bs.map fun x => x.count*x.block.shape.planes).sum

theorem layerLoad_grouped {bs : List BlockMultiplicity}
    (hb : bs.all (fun x => x.block.groupedFixed) = true) :
    layerLoad bs = 2*countLabel bs .four+3*countLabel bs .five+4*countLabel bs .two := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp hb
    rcases x with ⟨label,n⟩
    have h := ih tail
    cases label <;> simp [LocalBlock.groupedFixed] at head
    all_goals simp [layerLoad, countLabel, LocalBlock.shape] at h ⊢; omega

private def layerEntries (zs : List (BlockMultiplicity × ℕ)) (first : Bool) : List BlockMultiplicity :=
  zs.map fun (x,n) => ⟨x.block, if first then n else x.count-n⟩

private theorem layerEntries_grouped {zs : List (BlockMultiplicity × ℕ)} {f : Bool}
    (h : (zs.map Prod.fst).all (fun x => x.block.groupedFixed) = true) :
    (layerEntries zs f).all (fun x => x.block.groupedFixed) = true := by
  simpa [layerEntries, List.all_map, Function.comp_def] using h

private theorem split_count (zs : List (BlockMultiplicity × ℕ)) (b : LocalBlock)
    (h : zs.all (fun (x,n) => decide (n ≤ x.count)) = true) :
    countLabel (layerEntries zs true) b + countLabel (layerEntries zs false) b =
      countLabel (zs.map Prod.fst) b := by
  induction zs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    rcases x with ⟨x,n⟩
    have hn := of_decide_eq_true head
    have hh := ih tail
    by_cases he : x.block = b <;> simp [layerEntries, countLabel, he] at hh ⊢ <;> omega

/-- The checked first and second layer loads of the literal zip are exactly
the loads used by the graph construction. -/
theorem packed4_of_check {n : ℕ} {bs : List BlockMultiplicity} {allocation : List ℕ}
    (hb : bs.all (fun x => x.block.groupedFixed) = true)
    (hc : checkSquarePacking n bs allocation = true) :
    Nonempty (Packed4 n (countLabel bs .four) (countLabel bs .five) (countLabel bs .two)) := by
  let zs := bs.zip allocation
  have ⟨hpre,hcnt⟩ := Bool.and_eq_true_iff.mp hc
  have h := of_decide_eq_true hpre
  have hn : 11 ≤ n := h.1
  have hlen : allocation.length = bs.length := h.2.1
  have hf : zs.map Prod.fst = bs := List.map_fst_zip (by omega)
  let w₁ := countLabel (layerEntries zs true) .four
  let u₁ := countLabel (layerEntries zs true) .five
  let v₁ := countLabel (layerEntries zs true) .two
  have sw := split_count zs .four hcnt
  have su := split_count zs .five hcnt
  have sv := split_count zs .two hcnt
  rw [hf] at sw su sv
  change w₁ + _ = _ at sw
  change u₁ + _ = _ at su
  change v₁ + _ = _ at sv
  have hg : (zs.map Prod.fst).all (fun x => x.block.groupedFixed) = true := hf.symm ▸ hb
  have e₁ := layerLoad_grouped (layerEntries_grouped (f := true) hg)
  have e₂ := layerLoad_grouped (layerEntries_grouped (f := false) hg)
  have fslots : ∀ x ∈ bs, x.block.squareSlots = x.block.shape.planes := by
    intro x hx
    have hx' := List.all_eq_true.mp hb x hx
    rcases x with ⟨l,m⟩
    cases l <;> (first | rfl | contradiction)
  have lt₁ : layerLoad (layerEntries zs true) =
      (zs.map fun (x,n) => n*x.block.squareSlots).sum := by
    unfold layerLoad layerEntries
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨x,m⟩ hm
    change m*x.block.shape.planes = _
    exact congrArg (m * ·) (fslots x (hf ▸ List.mem_map.mpr ⟨_,hm,rfl⟩)).symm
  have lt₂ : layerLoad (layerEntries zs false) =
      (zs.map fun (x,n) => (x.count-n)*x.block.squareSlots).sum := by
    unfold layerLoad layerEntries
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨x,m⟩ hm
    change (x.count-m)*x.block.shape.planes = _
    exact congrArg ((x.count-m) * ·) (fslots x (hf ▸ List.mem_map.mpr ⟨_,hm,rfl⟩)).symm
  have h₁ := h.2.2.1
  have h₂ := h.2.2.2
  change (zs.map fun (x,n) => n*x.block.squareSlots).sum+8 ≤ n at h₁
  change (zs.map fun (x,n) => (x.count-n)*x.block.squareSlots).sum+5 ≤ n at h₂
  rw [← lt₁,e₁] at h₁
  rw [← lt₂,e₂] at h₂
  change 2*w₁+3*u₁+4*v₁+8 ≤ n at h₁
  refine ⟨⟨w₁,u₁,v₁,by omega,by omega,by omega,hn,h₁,?_⟩⟩
  rw [show countLabel bs .four-w₁ = countLabel (layerEntries zs false) .four by omega,
    show countLabel bs .five-u₁ = countLabel (layerEntries zs false) .five by omega,
    show countLabel bs .two-v₁ = countLabel (layerEntries zs false) .two by omega]
  exact h₂


def groupedSlotLabel {w u v : ℕ} : Fin w ⊕ Fin u ⊕ Fin v → LocalBlock :=
  Sum.elim (fun _ => .four) (Sum.elim (fun _ => .five) (fun _ => .two))

/-- The normalized square filling slots embed into the original list slots,
with labels preserved even when dimensions or counts coincide. -/
theorem exists_grouped_slots_embedding (bs : List BlockMultiplicity) :
    ∃ f : (Fin (countLabel bs .four) ⊕ Fin (countLabel bs .five) ⊕
        Fin (countLabel bs .two)) ↪ BlockSlots bs,
      ∀ z, (bs.get (f z).1).block = groupedSlotLabel z := by
  let E (b : LocalBlock) : Fin (countLabel bs b) ≃ SlotsOf bs b :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (card_slotsOf bs b).symm)
  let f : Fin (countLabel bs .four) ⊕ Fin (countLabel bs .five) ⊕ Fin (countLabel bs .two) →
      BlockSlots bs :=
    Sum.elim (fun i => (E .four i).val)
      (Sum.elim (fun i => (E .five i).val) (fun i => (E .two i).val))
  have hf (z) : (bs.get (f z).1).block = groupedSlotLabel z := by
    rcases z with i|i|i
    · exact (E .four i).property
    · exact (E .five i).property
    · exact (E .two i).property
  refine ⟨⟨f,?_⟩,hf⟩
  intro x y he
  have hlabel := (hf x).symm.trans ((congrArg (fun z => (bs.get z.1).block) he).trans (hf y))
  rcases x with i|i|i <;> rcases y with j|j|j
  all_goals simp [groupedSlotLabel] at hlabel
  · exact congrArg Sum.inl ((E .four).injective (Subtype.ext he))
  · exact congrArg (fun x => Sum.inr (Sum.inl x)) ((E .five).injective (Subtype.ext he))
  · exact congrArg (fun x => Sum.inr (Sum.inr x)) ((E .two).injective (Subtype.ext he))

end
end BDD.GeneralDegree.FixedRectangular
