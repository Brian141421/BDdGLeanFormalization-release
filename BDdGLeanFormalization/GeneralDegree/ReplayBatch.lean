module

public import BDdGLeanFormalization.GeneralDegree.Classification

/-! # Key-level replay and proof composition -/

namespace BDD.GeneralDegree

@[expose] public section

/-- A batch carries typed records. Every Boolean is checked against the
record's own key, so a batch cannot substantiate any key outside its image. -/
def checkBatch (records : List RootRecord) (registry : List MixedState) : Bool :=
  records.all (fun record => record.check record.key registry)

theorem checkBatch_sound {mixed : MixedState → Prop} {root : RootKey → Prop}
    {right : MixedState → InternalStep → RightSystem → Prop}
    (rules : RuleSoundness mixed root right) {registry : List MixedState}
    (inputs : ∀ s ∈ registry, mixed s) {records : List RootRecord}
    (h : checkBatch records registry = true) {key : RootKey}
    (hk : key ∈ records.map RootRecord.key) : root key := by
  obtain ⟨record,hr,rfl⟩ := List.mem_map.mp hk
  exact RootRecord.sound rules inputs (List.all_eq_true.mp h _ hr)

/-- A proven chunk exposes exactly the keys for which it supplies the rank assertion. -/
structure RankChunk (P : RootKey → Prop) where
  keys : List RootKey
  sound : ∀ key ∈ keys, P key

def RankChunk.ofBatch {mixed : MixedState → Prop} {root : RootKey → Prop}
    {right : MixedState → InternalStep → RightSystem → Prop}
    (rules : RuleSoundness mixed root right) {registry : List MixedState}
    (inputs : ∀ s ∈ registry, mixed s) {records : List RootRecord}
    (h : checkBatch records registry = true) : RankChunk root :=
  ⟨records.map RootRecord.key, fun _ hk => checkBatch_sound rules inputs h hk⟩

/-- Compose key coverage from any number of previously checked chunks.
The list comparison is on keys themselves and tolerates duplicate proofs. -/
theorem rank_of_covered_chunks {P : RootKey → Prop} (chunks : List (RankChunk P))
    (required : List RootKey) (h : required.Sublist (chunks.flatMap RankChunk.keys)) :
    ∀ key ∈ required, P key := by
  intro key hk
  obtain ⟨chunk,_,hm⟩ := List.mem_flatMap.mp (h.subset hk)
  exact chunk.sound key hm

/-- A lookup certificate yields the exact finite-band coverage premise of
the rank assembly. It compares a filtered statement-level key list. -/
theorem coversFiniteBand_of_sublist {direct : List RootKey} {records : List RootRecord}
    {registry : List MixedState}
    (h : (finiteKeys.filter (fun k => decide ((k.degree,k.height) ≠ (4,4)))).Sublist
      (direct ++ records.map RootRecord.key)) (hc : checkBatch records registry = true) :
    CoversFiniteBand direct records registry := by
  intro key hk he
  have hm := h.subset (List.mem_filter.mpr ⟨hk,decide_eq_true he⟩)
  rcases List.mem_append.mp hm with hd | hr
  · exact Or.inl hd
  · obtain ⟨record,hrec,rfl⟩ := List.mem_map.mp hr
    exact Or.inr ⟨record,hrec,List.all_eq_true.mp hc _ hrec⟩

end

end BDD.GeneralDegree
