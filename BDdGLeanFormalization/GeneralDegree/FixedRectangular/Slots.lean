module

public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.Templates
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! Reindexing marked copies preserves both their label and multiplicity. -/

namespace BDD.GeneralDegree.FixedRectangular

@[expose] public section

theorem card_blockSlots (bs : List BlockMultiplicity) :
    Fintype.card (BlockSlots bs) = (bs.map BlockMultiplicity.count).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    change (∑ i : Fin (bs.length+1), ((b :: bs).get i).count) = _
    rw [List.map_cons, List.sum_cons, Fin.sum_univ_succ]
    exact congrArg (b.count + ·) ih

section Filter

variable {A : Type*} (ps : List (BlockMultiplicity × A)) (keep : A → Bool)

/-- Retain the same marked groups, in their original list order. -/
def retainedGroups : List BlockMultiplicity :=
  (ps.filter (fun x => keep x.2)).map Prod.fst

/-- One copy of each original multiplicity, restricted to retained entries. -/
abbrev RetainedSlots :=
  Σ i : {i : Fin ps.length // keep (ps.get i).2 = true}, Fin (ps.get i.val).1.count

/-- A label comparison produces the unique original index for a retained
entry. Its multiplicity and the value of each copy index are preserved. -/
theorem exists_retainedSlots_equiv (hn : (ps.map Prod.fst).Nodup) :
    ∃ e : BlockSlots (retainedGroups ps keep) ≃ RetainedSlots ps keep,
      ∀ z, ((retainedGroups ps keep).get z.1 = (ps.get (e z).1.val).1) ∧
        (e z).2.val = z.2.val := by
  classical
  let NG := retainedGroups ps keep
  let Parent := {i : Fin ps.length // keep (ps.get i).2 = true}
  have hl (i : Fin NG.length) :
      ∃ j : Parent, NG.get i = (ps.get j.val).1 := by
    have hm := List.get_mem NG i
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
    obtain ⟨hmem, hk⟩ := List.mem_filter.mp hx
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    exact ⟨⟨j, hj.symm ▸ hk⟩, he.symm.trans (congrArg Prod.fst hj.symm)⟩
  choose f hf using hl
  have hget : Function.Injective (fun i : Fin ps.length => (ps.get i).1) := by
    intro i j hij
    have he := (List.nodup_iff_injective_get.mp hn)
      (show (ps.map Prod.fst).get (Fin.cast (List.length_map ..).symm i) =
        (ps.map Prod.fst).get (Fin.cast (List.length_map ..).symm j) by simpa using hij)
    exact Fin.ext (congrArg (fun z : Fin (ps.map Prod.fst).length => z.val) he)
  have hN : NG.Nodup := by
    apply List.Sublist.nodup _ hn
    exact (List.filter_sublist (p := fun x : BlockMultiplicity × A => keep x.2)).map _
  have he : Function.Bijective f := by
    constructor
    · intro i j hij
      exact List.nodup_iff_injective_get.mp hN
        ((hf i).trans ((congrArg (fun z : Parent => (ps.get z.val).1) hij).trans (hf j).symm))
    · intro j
      have hm : (ps.get j.val).1 ∈ NG :=
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.get_mem _ _, j.property⟩, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
      exact ⟨i, Subtype.ext (hget ((hf i).symm.trans hi))⟩
  let eg : Fin NG.length ≃ Parent := Equiv.ofBijective f he
  let e : BlockSlots NG ≃ RetainedSlots ps keep :=
    Equiv.sigmaCongr eg fun i => by
      change Fin (NG.get i).count ≃ Fin (ps.get (f i).val).1.count
      exact finCongr (congrArg BlockMultiplicity.count (hf i))
  exact ⟨e, fun z => ⟨hf z.1, rfl⟩⟩

end Filter

end
end BDD.GeneralDegree.FixedRectangular
