module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicRows
public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicTangent
public import BDdGLeanFormalization.Rank.NumericalReplay.PrimeQuotientSound
import Mathlib.Tactic

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay BDD.NestedPilot Set

variable {e : Exterior} {q h p : Nat} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem signed_lt (bound : p < 2^32) (v : UInt32) (hv : v.toNat < p)
    (b : Bool) : (signedCofactor p b v).toNat < p := by
  unfold signedCofactor
  split
  · rename_i cond
    have ne : v ≠ 0 := by simpa using (Bool.and_eq_true_iff.mp cond).2
    have pc : p.toUInt32.toNat = p := by simp; exact bound
    have le : v ≤ p.toUInt32 := UInt32.le_iff_toNat_le.mpr (pc.symm ▸ hv.le)
    rw [UInt32.toNat_sub_of_le _ _ le, pc]
    have nz : v.toNat ≠ 0 := fun eq => ne (UInt32.toNat_inj.mp eq)
    exact Nat.sub_lt (by omega) (Nat.pos_of_ne_zero nz)
  · exact hv

/-- A table lookup computes the entire signed cofactor sum. Distinct axes
ensure that at most one summand can contribute. -/
theorem cofactorEntry_sound (bound : p < 2^32)
    (ok : checkParents e (q+1) = true) (frame : Graph) (size : frame.size = q+1)
    (r : Fin (levelSize e (q+1))) (s : powersetCard (Fin (q+1+h)) (q+1))
    (axes : ∀ j : Fin (q+1), (termAt e (q+1) r.val j.val).axis =
        (powersetCard.ofFinEmbEquiv.symm s j).val)
    (i : Fin (q+1)) (a : Fin h) :
    let x := cofactorEntry p (cyclicWedge e p (without frame i.val))
      (axisTerm e (q+1) r.val (q+1+a.val))
    x.toNat < p ∧ (x.toNat : ZMod p) =
      (-1)^(q+i.val) * graphColumnVector (cyclicFrame p q h frame) (.inr (i,a)) s := by
  dsimp only [axisTerm]
  rw [← cyclicWedge_replacement bound ok frame size r s axes i a]
  cases found : (List.finRange (q+1)).find? (fun j =>
      (termAt e (q+1) r.val j.val).axis == q+1+a.val) with
  | none =>
    have absent (j : Fin (q+1)) : (termAt e (q+1) r.val j.val).axis ≠ q+1+a.val := by
      simpa using List.find?_eq_none.mp found j (by simp)
    simp [cofactorEntry, absent, (Fact.out : p.Prime).pos]
  | some j =>
    have hit := List.find?_some found
    simp only [beq_iff_eq] at hit
    have len : (without frame i.val).size = q := by simp [without]; omega
    have par := (checkParents_sound ok (Nat.lt_succ_self q) r.isLt j p frame).1
    have valid := (wedgePrefix_sound ok (Fact.out : p.Prime).one_lt bound
      (without frame i.val) q (by omega)).1.2 _ par
    constructor
    · simp only [Option.map_some, cofactorEntry, cyclicWedge, len]
      exact signed_lt bound _ valid _
    · rw [Finset.sum_eq_single j]
      · simp [hit, cofactorEntry]
      · intro b _ ne
        have miss : (termAt e (q+1) r.val b.val).axis ≠ q+1+a.val := by
          intro eq
          apply ne
          apply (powersetCard.ofFinEmbEquiv.symm s).injective
          apply Fin.ext
          rw [← axes, ← axes, eq, hit]
        simp [miss]
      · simp

/-- A row selection with its actual exterior labels. -/
structure BlockRows (e : Exterior) (q h : Nat) (rows : Array Nat)
    (label : Fin rows.size → powersetCard (Fin (q+1+h)) (q+1)) : Prop where
  valid : ∀ b : Fin rows.size, rows[b.val]! < levelSize e (q+1)
  axes : ∀ (b : Fin rows.size) (j : Fin (q+1)),
    (termAt e (q+1) rows[b.val]! j.val).axis =
      (powersetCard.ofFinEmbEquiv.symm (label b) j).val

variable {rows : Array Nat} {label : Fin rows.size → powersetCard (Fin (q+1+h)) (q+1)}

def blockTangent (e : Exterior) (rows : Array Nat) (p q h : Nat) (frame : Graph) :=
  tangent (axisTable e rows (q+1) h) rows p (q+1) h (cofactors e p frame)

/-- Each column index selects the same graph column and scalar across all blocks. -/
theorem tangent_sound (bound : p < 2^32) (ok : checkParents e (q+1) = true)
    (layout : BlockRows e q h rows label) (frame : Graph) (size : frame.size = q+1)
    (hh : 0 < h) (col : Nat) (hc : col < (q+1)*h+1) :
    let x := (blockTangent e rows p q h frame)[col]!
    Canonical p rows.size x ∧
      ∀ b : Fin rows.size, decodePrime p rows.size x b =
        if col = 0 then graphColumnVector (cyclicFrame p q h frame) (.inl ()) (label b)
        else (-1)^(q+(col-1)/h) * graphColumnVector (cyclicFrame p q h frame)
          (.inr (⟨(col-1)/h, by
            by_cases hz : col = 0
            · simp [hz]
            · exact (Nat.div_lt_iff_lt_mul hh).mpr (by omega)⟩,
            ⟨(col-1)%h, Nat.mod_lt _ hh⟩)) (label b) := by
  have di : (col-1)/h < q+1 := (Nat.div_lt_iff_lt_mul hh).mpr (by
    have : 0 < (q+1)*h := Nat.mul_pos (by omega) hh
    omega)
  have da := Nat.mod_lt (col-1) hh
  dsimp only [blockTangent, tangent]
  rw [getElem!_pos _ _ (by simpa using hc), Array.getElem_ofFn]
  by_cases zero : col = 0
  · simp only [zero, beq_self_eq_true, ite_true, cofactors]
    have valid := (wedgePrefix_sound ok (Fact.out : p.Prime).one_lt bound frame _ le_rfl).1
    refine ⟨⟨by simp, fun b hb => ?_⟩, fun b => ?_⟩
    · simpa [getElem!_pos, hb, cyclicWedge, size] using valid.2 _ (layout.valid ⟨b,hb⟩)
    · simpa [decodePrime, getElem!_pos, b.isLt] using
        cyclicWedge_radial (Fact.out : p.Prime).one_lt bound ok frame size
          ⟨_, layout.valid b⟩ (label b) (layout.axes b)
  · simp only [beq_iff_eq, zero, ite_false, cofactors, axisTable]
    rw [getElem!_pos _ _ (by simpa [size] using di), Array.getElem_map, Array.getElem_range,
        getElem!_pos _ _ (by simpa using da), Array.getElem_ofFn]
    have spec (b : Fin rows.size) := cofactorEntry_sound bound ok frame size
      ⟨_, layout.valid b⟩ (label b) (layout.axes b) ⟨_,di⟩ ⟨_,da⟩
    refine ⟨⟨by simp, fun b hb => ?_⟩, fun b => ?_⟩
    · simpa [getElem!_pos, hb] using (spec ⟨b,hb⟩).1
    · simpa [decodePrime, getElem!_pos, b.isLt] using (spec b).2

/-- The state built by the executable has all its pivots in the span of
the restricted graph columns, for any number of seed frames. -/
theorem seedBlock_sound (bound : p < 2^32) (ok : checkParents e (q+1) = true)
    (layout : BlockRows e q h rows label) (hh : 0 < h) (seeds : Array Graph)
    (sizes : ∀ i : Fin seeds.size, (seeds[i.val]!).size = q+1) :
    (seedBlock (axisTable e rows (q+1) h) rows p (q+1) h (seeds.map (cofactors e p))).SoundAt
      (Submodule.span (ZMod p) (range (fun a : Fin seeds.size × GraphColumn q h =>
        fun b : Fin rows.size => graphColumnVector (cyclicFrame p q h seeds[a.1.val]!)
          a.2 (label b)))) := by
  let S := Submodule.span (ZMod p) (range (fun a : Fin seeds.size × GraphColumn q h =>
    fun b : Fin rows.size => graphColumnVector (cyclicFrame p q h seeds[a.1.val]!) a.2 (label b)))
  unfold seedBlock
  apply Array.foldl_induction (fun _ state => PrimeState.SoundAt state S)
    (PrimeState.empty_soundAt S bound)
  intro j _ hs
  simp only [Fin.getElem_fin, Array.getElem_map]
  let seed : Fin seeds.size := ⟨j.val, by simpa using j.isLt⟩
  let f := seeds[seed.val]!
  have sz : f.size = q+1 := sizes seed
  let cols := blockTangent e rows p q h f
  have count : cols.size = (q+1)*h+1 := by simp [cols, blockTangent, tangent]
  have entry (i : Fin cols.size) :=
    tangent_sound bound ok layout f sz hh i.val (count ▸ i.isLt)
  have gen (c : GraphColumn q h) :
      (fun b => graphColumnVector (cyclicFrame p q h f) c (label b)) ∈ S :=
    Submodule.subset_span ⟨(seed,c),rfl⟩
  have eq : seeds[j.val]'(by simpa using j.isLt) = f := by
    simp [f, seed, getElem!_pos, show j.val < seeds.size by simpa using j.isLt]
  rw [eq]
  apply PrimeState.insertAll_sound hs cols
  · intro i
    have := (entry i).1
    rwa [getElem!_pos cols i.val i.isLt] at this
  · intro i
    have v := funext (entry i).2
    rw [getElem!_pos cols i.val i.isLt] at v
    simp only [Fin.getElem_fin, v]
    split_ifs
    · exact gen (.inl ())
    · exact S.smul_mem ((-1 : ZMod p)^(q+(i.val-1)/h)) (gen (.inr (_, _)))

/-- The runtime row filter selects each coordinate of the indicated
mathematical character fibre exactly once. -/
theorem characterRows_of_layout {C : Type} (χ : powersetCard (Fin (q+1+h)) (q+1) → C)
    (c : C) (code : Nat)
    (L : Fin (levelSize e (q+1)) ≃ powersetCard (Fin (q+1+h)) (q+1))
    (spec : ∀ i, (∀ j : Fin (q+1), (termAt e (q+1) i.val j.val).axis =
      (powersetCard.ofFinEmbEquiv.symm (L i) j).val) ∧
      (e.characters[i.val]! = code ↔ χ (L i) = c)) :
    let rs := characterRows e (q+1) code
    ∃ idx : Fin rs.size ≃ {s // χ s = c},
      BlockRows e q h rs (fun b => (idx b).val) := by
  let rs := characterRows e (q+1) code
  have mem (r : Nat) : r ∈ rs ↔ r < levelSize e (q+1) ∧ e.characters[r]! = code := by
    simp only [rs, characterRows, Array.mem_filter, Array.mem_range, beq_iff_eq]
  have atRow (b : Fin rs.size) := (mem rs[b.val]!).mp
    (by rw [getElem!_pos rs b.val b.isLt]; exact Array.getElem_mem b.isLt)
  let row (b : Fin rs.size) : Fin (levelSize e (q+1)) := ⟨_,(atRow b).1⟩
  let idx (b : Fin rs.size) : {s // χ s = c} :=
    ⟨L (row b), (spec (row b)).2.mp (atRow b).2⟩
  have bij : Function.Bijective idx := by
    constructor
    · intro a b eq
      have val : row a = row b := L.injective (congrArg Subtype.val eq)
      have distinct : rs.toList.Nodup := by
        unfold rs characterRows
        rw [Array.toList_filter, Array.toList_range]
        exact List.nodup_range.filter _
      apply Fin.ext
      apply distinct.eq_of_getElem_eq (by simp) (by simp)
      simpa [row, getElem!_pos, a.isLt, b.isLt] using congrArg Fin.val val
    · intro s
      let r := L.symm s.val
      have eq : L r = s.val := L.apply_symm_apply _
      have present : r.val ∈ rs := (mem _).mpr ⟨r.isLt, by
        rw [(spec r).2, eq, s.property]⟩
      obtain ⟨i,hi,he⟩ := Array.getElem_of_mem present
      refine ⟨⟨i,hi⟩, Subtype.ext ?_⟩
      have roweq : row ⟨i,hi⟩ = r := Fin.ext (by simpa [row, getElem!_pos, hi] using he)
      exact (congrArg L roweq).trans eq
  exact ⟨Equiv.ofBijective idx bij, fun b => (atRow b).1, fun b => (spec (row b)).1⟩

theorem characterRows_layout {weights : Array Nat}
    (checked : checkCyclicRows e (q+1+h) (q+1) (choose (q+1+h) (q+1)) weights = true)
    (w : Fin (q+1+h) → Fin (q+1+h))
    (hw : ∀ a, weights[a.val]! = (w a).val) (c : Fin (q+1+h)) :
    let rs := characterRows e (q+1) c.val
    ∃ idx : Fin rs.size ≃ {s // graphCharacter (q := q) w (by omega) s = c},
      BlockRows e q h rs (fun b => (idx b).val) := by
  obtain ⟨L, spec⟩ := checkCyclicRows_layout checked w hw
  apply characterRows_of_layout (graphCharacter (q := q) w (by omega)) c c.val L
  intro i
  exact ⟨(spec i).1, by rw [(spec i).2, Fin.ext_iff]⟩

open RankCertificate

/-- The pivot kernel bound depends only on the row labelling. -/
theorem labelledBlock_sound {C : Type} (χ : powersetCard (Fin (q+1+h)) (q+1) → C)
    (c : C) (rs : Array Nat)
    (layoutOK : ∃ idx : Fin rs.size ≃ {s // χ s = c},
      BlockRows e q h rs (fun b => (idx b).val))
    (bound : p < 2^32) (ok : checkParents e (q+1) = true)
    (hh : 0 < h) (seeds : Array Graph)
    (sizes : ∀ i : Fin seeds.size, (seeds[i.val]!).size = q+1) :
    let block := seedBlock (axisTable e rs (q+1) h) rs p (q+1) h (seeds.map (cofactors e p))
    let v := fun a : Fin seeds.size × GraphColumn q h =>
      graphColumnVector (cyclicFrame p q h seeds[a.1.val]!) a.2
    ∃ (idx : Fin rs.size ≃ {s // χ s = c}) (dim : block.size = rs.size),
      let E := LinearEquiv.funCongrLeft (ZMod p) (ZMod p) idx
      let Q := (block.quotientMap p rs.size dim).comp E.toLinearMap
      BlockRows e q h rs (fun b => (idx b).val) ∧
      Q.ker ≤ Submodule.span (ZMod p) (range (restrictBlock χ c ∘ v)) ∧
      block.rank = Module.finrank (ZMod p) Q.ker := by
  intro block v
  obtain ⟨idx, layout⟩ := layoutOK
  have sound := seedBlock_sound bound ok layout hh seeds sizes
  refine ⟨idx, sound.dimension, ?_⟩
  intro E Q
  let S := Submodule.span (ZMod p) (range (restrictBlock χ c ∘ v))
  have mapped : Q.ker.map E.toLinearMap = block.pivotSpan p rs.size := by
    unfold Q
    rw [LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective E.surjective,
      PrimeState.quotientMap_ker sound]
  refine ⟨layout, ?_, ?_⟩
  · have le : Q.ker.map E.toLinearMap ≤ S.map E.toLinearMap := by
      rw [mapped]
      apply le_trans sound.pivotSpan_le
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact ⟨(restrictBlock χ c ∘ v) a, Submodule.subset_span ⟨a,rfl⟩, rfl⟩
    exact (Submodule.map_le_map_iff_of_injective E.injective _ _).mp le
  · rw [← E.finrank_map_eq Q.ker, mapped]
    exact sound.rank_eq_finrank_pivotSpan

/-- Both local hypotheses of rank_add_cyclicOrbit, with the block and
quotient map computed by the executable, transported to character coordinates. -/
theorem characterBlock_sound {weights : Array Nat}
    (checked : checkCyclicRows e (q+1+h) (q+1) (choose (q+1+h) (q+1)) weights = true)
    (w : Fin (q+1+h) → Fin (q+1+h))
    (hw : ∀ a, weights[a.val]! = (w a).val) (c : Fin (q+1+h))
    (bound : p < 2^32) (ok : checkParents e (q+1) = true)
    (hh : 0 < h) (seeds : Array Graph)
    (sizes : ∀ i : Fin seeds.size, (seeds[i.val]!).size = q+1) :
    let rs := characterRows e (q+1) c.val
    let block := seedBlock (axisTable e rs (q+1) h) rs p (q+1) h (seeds.map (cofactors e p))
    let χ := graphCharacter (q := q) w (by omega)
    let v := fun a : Fin seeds.size × GraphColumn q h =>
      graphColumnVector (cyclicFrame p q h seeds[a.1.val]!) a.2
    ∃ (idx : Fin rs.size ≃ {s // χ s = c}) (dim : block.size = rs.size),
      let E := LinearEquiv.funCongrLeft (ZMod p) (ZMod p) idx
      let Q := (block.quotientMap p rs.size dim).comp E.toLinearMap
      BlockRows e q h rs (fun b => (idx b).val) ∧
      Q.ker ≤ Submodule.span (ZMod p) (range (restrictBlock χ c ∘ v)) ∧
      block.rank = Module.finrank (ZMod p) Q.ker := by
  exact labelledBlock_sound _ c _ (characterRows_layout checked w hw c)
    bound ok hh seeds sizes

end
end BDD.GeneralDegree.ArchivedMatrices
