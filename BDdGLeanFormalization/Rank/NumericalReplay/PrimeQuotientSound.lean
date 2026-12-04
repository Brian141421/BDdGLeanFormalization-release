module

public import BDdGLeanFormalization.Rank.NumericalReplay.PrimeSound

/-! # Exact quotient coordinates from the dense modular pivot table -/

namespace BDD.NumericalReplay

@[expose] public section

open RankCertificate

variable {p n : Nat} [Fact p.Prime]

private abbrev End (p n : Nat) := (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)

/-- Algebraic counterpart of a step of executable forward elimination. -/
def PrimeState.clearAt (s : PrimeState) (p n i : Nat) [Fact p.Prime] :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
  if hi : i < n then
    if s.pivots[i]!.isEmpty then LinearMap.id else clear (decodePrime p n s.pivots[i]!) ⟨i,hi⟩
  else LinearMap.id

def PrimeState.residualMap (s : PrimeState) (p n : Nat) [Fact p.Prime] :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
  (Array.range n).foldl (fun Q i => (s.clearAt p n i).comp Q) LinearMap.id

private theorem PrimeState.clearAt_occupied {s : PrimeState} (i : Fin n)
    (occ : i ∈ s.occupied n) :
    s.clearAt p n i.val = clear (decodePrime p n s.pivots[i.val]!) i := by
  have filled := PrimeState.mem_occupied.mp occ
  simp [PrimeState.clearAt, i.isLt, filled]

private theorem PrimeState.clearAt_empty {s : PrimeState} (i : Fin n)
    (empty : i ∉ s.occupied n) :
    s.clearAt p n i.val = LinearMap.id := by
  have available : s.pivots[i.val]!.isEmpty = true := by
    cases e : s.pivots[i.val]!.isEmpty
    · exact (empty (PrimeState.mem_occupied.mpr e)).elim
    · rfl
  simp [PrimeState.clearAt, i.isLt, available]

private theorem PrimeState.eliminateStep_decode {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S)
    (x : Dense) (hx : Canonical p n x) (i : Fin n) :
    Canonical p n (s.eliminateStep x i.val) ∧
      decodePrime p n (s.eliminateStep x i.val) = s.clearAt p n i.val (decodePrime p n x) := by
  by_cases occ : i ∈ s.occupied n
  · have filled := PrimeState.mem_occupied.mp occ
    rw [s.clearAt_occupied i occ]
    by_cases zero : x[i.val]! = 0
    · have hzero := (decodePrime_eq_zero_iff hx i).2 zero
      simpa [PrimeState.eliminateStep, zero, clear_fixed _ _ _ hzero] using hx
    · have nonzero : (x[i.val]! == 0) = false := Bool.eq_false_iff.mpr (fun e => zero (beq_iff_eq.mp e))
      obtain ⟨valid, _, one, earlier⟩ := hs.pivot i occ
      simpa [PrimeState.eliminateStep, filled, nonzero, zero] using
        reduce_clear s.prime hs.modulus x s.pivots[i.val]! i hx valid one earlier
  · have vacant : s.pivots[i.val]!.isEmpty = true := by
      cases h : s.pivots[i.val]!.isEmpty
      · exact (occ (PrimeState.mem_occupied.mpr h)).elim
      · rfl
    simp [PrimeState.eliminateStep, vacant, s.clearAt_empty i occ, hx]

/-- Every coordinate of the compiled elimination agrees with a linear map. -/
theorem PrimeState.eliminate_decode {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S)
    (x : Dense) (hx : Canonical p n x) :
    Canonical p n (s.eliminate x) ∧ decodePrime p n (s.eliminate x) =
      s.residualMap p n (decodePrime p n x) := by
  let step := fun (Q : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) i =>
    (s.clearAt p n i).comp Q
  have go (is : List Nat) (indices : ∀ i ∈ is, i < n) (y : Dense) (hy : Canonical p n y)
      (Q : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
      (align : decodePrime p n y = Q (decodePrime p n x)) :
      Canonical p n (is.foldl s.eliminateStep y) ∧
        decodePrime p n (is.foldl s.eliminateStep y) = (is.foldl step Q) (decodePrime p n x) := by
    induction is generalizing y Q with
    | nil => exact ⟨hy, align⟩
    | cons i is ih =>
      let j : Fin n := ⟨i, indices i (by simp)⟩
      obtain ⟨valid, relation⟩ := PrimeState.eliminateStep_decode hs y hy j
      exact ih (fun i hi => indices i (List.mem_cons_of_mem _ hi)) _ valid _
        (relation.trans (congrArg (s.clearAt p n i) align))
  unfold PrimeState.eliminate PrimeState.residualMap
  rw [hs.dimension, ← Array.foldl_toList, ← Array.foldl_toList]
  exact go _ (by simp) x hx LinearMap.id rfl

theorem PrimeState.residualMap_sub_mem {s : PrimeState} (x : Fin n → ZMod p) :
    s.residualMap p n x - x ∈ s.pivotSpan p n := by
  let T := s.pivotSpan p n
  unfold PrimeState.residualMap
  apply Array.foldl_induction (fun _ (Q : End p n) => Q x - x ∈ T)
  · simp
  · intro j Q ih
    let i : Fin n := ⟨(Array.range n)[j], by simpa using j.isLt⟩
    change s.clearAt p n i.val (Q x) - x ∈ T
    by_cases occ : i ∈ s.occupied n
    · rw [s.clearAt_occupied i occ]
      let v := decodePrime p n s.pivots[i.val]!
      have mem : v ∈ T := Submodule.subset_span ⟨⟨i,occ⟩, rfl⟩
      have step : clear v i (Q x) - Q x ∈ T := by
        change Q x - (Q x i) • ((v i)⁻¹ • v) - Q x ∈ T
        rw [sub_sub_cancel_left]
        exact T.neg_mem (T.smul_mem _ (T.smul_mem _ mem))
      have add := T.add_mem step ih
      rwa [sub_add_sub_cancel] at add
    · simpa only [s.clearAt_empty i occ, LinearMap.id_apply] using ih

theorem PrimeState.residualMap_zero_at {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S)
    (x : Fin n → ZMod p) (i : Fin n) (occ : i ∈ s.occupied n) :
    s.residualMap p n x i = 0 := by
  unfold PrimeState.residualMap
  have h : ∀ i : Fin n, i ∈ s.occupied n → i.val < (Array.range n).size →
      ((Array.range n).foldl (fun Q j => (s.clearAt p n j).comp Q) LinearMap.id) x i = 0 := by
    apply Array.foldl_induction (fun k (Q : End p n) =>
      ∀ i : Fin n, i ∈ s.occupied n → i.val < k → Q x i = 0)
    · intro i _ hi
      omega
    · intro j Q ih i oi hi
      let k : Fin n := ⟨j.val, by simpa using j.isLt⟩
      have jeq : (Array.range n)[j] = k.val := by simp [k]
      simp only [LinearMap.comp_apply, jeq]
      by_cases ok : k ∈ s.occupied n
      · rw [s.clearAt_occupied k ok]
        obtain ⟨_, _, one, earlier⟩ := hs.pivot k ok
        by_cases ij : i.val < j.val
        · rw [clear_apply, ih i oi ij, earlier i ij, mul_zero, mul_zero, sub_zero]
        · have eq : i = k := Fin.ext (by dsimp [k]; omega)
          subst i
          exact clear_pivot _ _ _ (by rw [one]; exact one_ne_zero)
      · rw [s.clearAt_empty k ok, LinearMap.id_apply]
        apply ih i oi
        by_contra hn
        have eq : i = k := Fin.ext (by dsimp [k]; omega)
        exact ok (eq ▸ oi)
  exact h i occ (by simp)

theorem PrimeState.residualMap_fixes {s : PrimeState} {x : Fin n → ZMod p}
    (zeros : ∀ i : Fin n, i ∈ s.occupied n → x i = 0) :
    s.residualMap p n x = x := by
  unfold PrimeState.residualMap
  apply Array.foldl_induction (fun _ (Q : End p n) => Q x = x) rfl
  intro j Q ih
  let i : Fin n := ⟨(Array.range n)[j], by simpa using j.isLt⟩
  change s.clearAt p n i.val (Q x) = x
  rw [ih]
  by_cases occ : i ∈ s.occupied n
  · rw [s.clearAt_occupied i occ, clear_fixed _ _ _ (zeros i occ)]
  · rw [s.clearAt_empty i occ, LinearMap.id_apply]

private theorem PrimeState.residualMap_pivot {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S)
    (i : Fin n) (occ : i ∈ s.occupied n) :
    s.residualMap p n (decodePrime p n s.pivots[i.val]!) = 0 := by
  let v := decodePrime p n s.pivots[i.val]!
  obtain ⟨_, _, one, before⟩ := hs.pivot i occ
  unfold PrimeState.residualMap
  have h : ((Array.range n).foldl (fun Q j => (s.clearAt p n j).comp Q) LinearMap.id) v =
      (if i.val < (Array.range n).size then 0 else v) := by
    apply Array.foldl_induction (fun j (Q : End p n) => Q v = if i.val < j then 0 else v)
    · simp
    · intro j Q ih
      let k : Fin n := ⟨j.val, by simpa using j.isLt⟩
      have jeq : (Array.range n)[j] = k.val := by simp [k]
      simp only [LinearMap.comp_apply, jeq, ih]
      by_cases lt : i.val < j.val
      · have next : i.val < j.val+1 := by omega
        simp [lt, next]
      · rw [ite_eq_right lt]
        by_cases eq : i.val = j.val
        · have same : k = i := Fin.ext eq.symm
          have next : i.val < j.val+1 := by omega
          rw [same, s.clearAt_occupied i occ, ite_eq_left next]
          funext a
          change clear v i v a = 0
          have vi : v i = 1 := one
          rw [clear_apply, vi, inv_one, one_mul, one_mul, sub_self]
        · have earlier : k < i := by change j.val < i.val; omega
          have next : ¬ i.val < j.val+1 := by omega
          rw [ite_eq_right next]
          by_cases ok : k ∈ s.occupied n
          · rw [s.clearAt_occupied k ok, clear_fixed _ _ _ (before k earlier)]
          · rw [s.clearAt_empty k ok, LinearMap.id_apply]
  simpa [i.isLt] using h

/-- The kernel discards exactly the span of the computed pivot columns. -/
theorem PrimeState.residualMap_ker {s : PrimeState} {S : Submodule (ZMod p) (Fin n → ZMod p)}
    (hs : s.SoundAt S) : (s.residualMap p n).ker = s.pivotSpan p n := by
  apply le_antisymm
  · intro x hx
    have d := s.residualMap_sub_mem (p := p) x
    rw [LinearMap.mem_ker.mp hx, zero_sub] at d
    exact (s.pivotSpan p n).neg_mem_iff.mp d
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (PrimeState.residualMap_pivot hs i.val i.property)

theorem PrimeState.mem_keep {s : PrimeState} (i : Nat) :
    i ∈ s.keep ↔ i < s.size ∧ s.pivots[i]!.isEmpty = true := by
  rw [PrimeState.keep, Array.mem_filter, Array.mem_range]

/-- Row of the original matrix corresponding to a retained coordinate. -/
def PrimeState.keptRow (s : PrimeState) (size : s.size = n) (i : Fin s.keep.size) : Fin n :=
  ⟨s.keep[i], size ▸ ((PrimeState.mem_keep s.keep[i]).mp (Array.getElem_mem i.isLt)).1⟩

def PrimeState.quotientMap (s : PrimeState) (p n : Nat) [Fact p.Prime] (size : s.size = n) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin s.keep.size → ZMod p) :=
  (LinearMap.funLeft (ZMod p) (ZMod p) (s.keptRow size)).comp (s.residualMap p n)

/-- Exact coordinate semantics of the array returned by the compiled projection. -/
theorem PrimeState.project_decode {s : PrimeState} {S : Submodule (ZMod p) (Fin n → ZMod p)}
    (hs : s.SoundAt S) (x : Dense) (hx : Canonical p n x) :
    Canonical p s.keep.size (s.project s.keep x) ∧
    decodePrime p s.keep.size (s.project s.keep x) =
      s.quotientMap p n hs.dimension (decodePrime p n x) := by
  obtain ⟨valid, relation⟩ := PrimeState.eliminate_decode hs x hx
  have coord (i : Fin s.keep.size) : (s.project s.keep x)[i.val]! =
      (s.eliminate x)[(s.keptRow hs.dimension i).val]! := by
    simp [PrimeState.project, PrimeState.keptRow, getElem!_pos, i.isLt]
  refine ⟨⟨by simp [PrimeState.project], fun i hi => ?_⟩, ?_⟩
  · rw [coord ⟨i,hi⟩]
    exact valid.2 _ (s.keptRow hs.dimension ⟨i,hi⟩).isLt
  · funext i
    change ((s.project s.keep x)[i.val]!.toNat : ZMod p) =
      s.residualMap p n (decodePrime p n x) (s.keptRow hs.dimension i)
    rw [coord]
    exact congrFun relation _

/-- Deleting the cleared entries leaves the same kernel as full elimination. -/
theorem PrimeState.quotientMap_ker {s : PrimeState} {S : Submodule (ZMod p) (Fin n → ZMod p)}
    (hs : s.SoundAt S) : (s.quotientMap p n hs.dimension).ker = s.pivotSpan p n := by
  rw [← PrimeState.residualMap_ker hs]
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro projected
    funext j
    by_cases occ : j ∈ s.occupied n
    · exact PrimeState.residualMap_zero_at hs x j occ
    · have unused : s.pivots[j.val]!.isEmpty = true := by
        cases h : s.pivots[j.val]!.isEmpty
        · exact (occ (PrimeState.mem_occupied.mpr h)).elim
        · rfl
      have mem : j.val ∈ s.keep :=
        (PrimeState.mem_keep j.val).mpr ⟨hs.dimension.symm ▸ j.isLt, unused⟩
      obtain ⟨k, hk, same⟩ := Array.mem_iff_getElem.mp mem
      have axis : s.keptRow hs.dimension ⟨k,hk⟩ = j := Fin.ext same
      have read := congrFun projected ⟨k,hk⟩
      change s.residualMap p n x (s.keptRow hs.dimension ⟨k,hk⟩) = 0 at read
      rwa [axis] at read
  · intro cleared
    simp [PrimeState.quotientMap, cleared]

theorem PrimeState.keptRow_injective {s : PrimeState} (size : s.size = n) :
    Function.Injective (s.keptRow size) := by
  have nodup : s.keep.toList.Nodup := by
    unfold PrimeState.keep
    rw [Array.toList_filter, Array.toList_range]
    exact List.nodup_range.filter _
  intro i j eq
  apply Fin.ext
  exact nodup.eq_of_getElem_eq (by simp) (by simp)
    (congrArg Fin.val eq)

theorem PrimeState.quotientMap_surjective {s : PrimeState} (size : s.size = n) :
    Function.Surjective (s.quotientMap p n size) := by
  classical
  intro y
  let row := s.keptRow size
  let x (i : Fin n) : ZMod p := if h : ∃ j, row j = i then y (Classical.choose h) else 0
  have fixes : s.residualMap p n x = x := by
    apply PrimeState.residualMap_fixes
    intro i occ
    have omitted : ¬∃ j, row j = i := by
      rintro ⟨j, rfl⟩
      have empty := (PrimeState.mem_keep s.keep[j]).mp (Array.getElem_mem j.isLt)
      have filled := PrimeState.mem_occupied.mp occ
      change s.pivots[s.keep[j]]!.isEmpty = false at filled
      rw [empty.2] at filled
      contradiction
    simp [x, omitted]
  refine ⟨x, ?_⟩
  funext j
  change s.residualMap p n x (row j) = y j
  rw [fixes]
  have present : ∃ i, row i = row j := ⟨j,rfl⟩
  have chosen : Classical.choose present = j :=
    PrimeState.keptRow_injective size (Classical.choose_spec present)
  simp [x, dite_eq_left present, chosen]

/-- The runtime's nonpivot coordinates realize the quotient by its pivot space. -/
noncomputable def PrimeState.quotientEquiv {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S) :
    ((Fin n → ZMod p) ⧸ s.pivotSpan p n) ≃ₗ[ZMod p] (Fin s.keep.size → ZMod p) :=
  (Submodule.quotEquivOfEq _ _ (PrimeState.quotientMap_ker hs).symm).trans
    ((s.quotientMap p n hs.dimension).quotKerEquivOfSurjective
      (PrimeState.quotientMap_surjective hs.dimension))

/-- Two-stage dense elimination adds the pivot count and the rank of the
remaining columns in quotient coordinates. -/
theorem PrimeState.rank_add_project_le {s : PrimeState} {S : Submodule (ZMod p) (Fin n → ZMod p)}
    (hs : s.SoundAt S) (columns : Array Dense) (valid : ∀ i : Fin columns.size, Canonical p n columns[i]) :
    let projected := columns.map (s.project s.keep)
    let T := Submodule.span (ZMod p) (Set.range (fun i : Fin columns.size => decodePrime p n columns[i]))
    s.rank + ((PrimeState.empty s.keep.size p).insertAll projected).rank ≤
      Module.finrank (ZMod p) (S ⊔ T : Submodule (ZMod p) (Fin n → ZMod p)) := by
  dsimp only
  let projected := columns.map (s.project s.keep)
  let T := Submodule.span (ZMod p) (Set.range (fun i : Fin columns.size => decodePrime p n columns[i]))
  let Q := s.quotientMap p n hs.dimension
  let U := T.map Q
  have hp : p < 2^32 := hs.modulus ▸ s.prime.toNat_lt
  have projection (i : Fin projected.size) :
      Canonical p s.keep.size projected[i] ∧ decodePrime p s.keep.size projected[i] ∈ U := by
    let j : Fin columns.size := ⟨i.val, by simpa [projected] using i.isLt⟩
    have entry : projected[i] = s.project s.keep columns[j] := by simp [projected, j]
    rw [entry]
    obtain ⟨can, maps⟩ := PrimeState.project_decode hs columns[j] (valid j)
    exact ⟨can, maps ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨j,rfl⟩)⟩
  have checked := PrimeState.insertAll_sound (PrimeState.empty_soundAt U hp)
    projected (fun i => (projection i).1) (fun i => (projection i).2)
  change s.rank + ((PrimeState.empty s.keep.size p).insertAll projected).rank ≤
    Module.finrank (ZMod p) (S ⊔ T : Submodule (ZMod p) (Fin n → ZMod p))
  calc
    _ ≤ Module.finrank (ZMod p) (s.pivotSpan p n) + Module.finrank (ZMod p) U :=
      Nat.add_le_add hs.rank_eq_finrank_pivotSpan.le checked.rank_le
    _ = Module.finrank (ZMod p) (s.pivotSpan p n ⊔ T : Submodule (ZMod p) (Fin n → ZMod p)) := by
      have ker : Q.ker = s.pivotSpan p n := PrimeState.quotientMap_ker hs
      rw [← ker]
      exact (finrank_sup_eq_of_ker Q T).symm
    _ ≤ _ := Submodule.finrank_mono (sup_le_sup_right hs.pivotSpan_le _)

end
end BDD.NumericalReplay
