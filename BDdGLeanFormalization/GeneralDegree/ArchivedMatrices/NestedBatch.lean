module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.NestedRows
public import BDdGLeanFormalization.Rank.NestedQuotient
import Mathlib.Tactic

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open RankCertificate BDD.NumericalReplay BDD.NestedPilot Set Module

variable {q h d : Nat} {weights : Array Nat} {e : Exterior}

def batchFrames (batch : List SignSeed) : Array Graph := (batch.map SignSeed.rows).toArray

/-- Dense reference elimination of the initial full-group seeds. The table
is per character and the seed cofactors are shared by all characters. -/
def batchRank (e : Exterior) (k h d : Nat) (batch : List SignSeed) : Nat :=
  let seeds := (batchFrames batch).map (cofactors e 3)
  (List.ofFn fun c : Fin (2^d) =>
    let rows := characterRows e k c.val
    (seedBlock (axisTable e rows k h) rows 3 k h seeds).rank).sum

private theorem seed_in_batch (batch rest : List SignSeed) (r : Nat)
    (groups : ∀ z ∈ batch, z.group = 2^d) (seed : SignSeed) (mem : seed ∈ batch) :
    orbitSpan (signCharacter q h d weights) Finset.univ
      (graphColumnVector (seedFrame (ZMod 3) q h seed)) ≤
    nestedSpan (ZMod 3) q h weights (batch ++ rest) ((batch.map SignSeed.group).sum+r) := by
  induction batch with
  | nil => simp at mem
  | cons z zs ih =>
    rw [List.cons_append, List.map_cons, List.sum_cons, Nat.add_assoc z.group,
      nestedSpan_cons weights z _ (groups z (by simp))]
    rcases List.mem_cons.mp mem with rfl|later
    · exact le_sup_left
    · exact le_sup_of_le_right (ih (fun s hs => groups s (by simp [hs])) later)

private theorem batch_orbit_le (batch rest : List SignSeed) (r : Nat)
    (groups : ∀ z ∈ batch, z.group = 2^d) :
    let seeds := batchFrames batch
    orbitSpan (signCharacter q h d weights) Finset.univ
      (fun a : Fin seeds.size × GraphColumn q h =>
        graphColumnVector (cyclicFrame 3 q h seeds[a.1.val]!) a.2) ≤
    nestedSpan (ZMod 3) q h weights (batch ++ rest) ((batch.map SignSeed.group).sum+r) := by
  intro seeds
  apply Submodule.span_le.mpr
  rintro _ ⟨bits,sub,⟨j,c⟩,rfl⟩
  have mem : seeds[j.val]! ∈ seeds := by
    rw [getElem!_pos seeds j.val j.isLt]
    exact Array.getElem_mem j.isLt
  change _ ∈ (batch.map SignSeed.rows).toArray at mem
  obtain ⟨seed, inside, eq⟩ := List.mem_map.mp (List.mem_toArray.mp mem)
  apply seed_in_batch batch rest r groups seed inside
  apply Submodule.subset_span
  refine ⟨bits, sub, c, ?_⟩
  unfold seedFrame
  rw [eq]
  rfl

/-- Every computed pivot is counted inside the original literal matrix.
The bound also applies to every longer prefix containing this batch. -/
theorem batchRank_le (rowsOK : checkSignRows e (q+1+h) (q+1) d weights = true)
    (parents : checkParents e (q+1) = true) (hh : 0 < h)
    (batch rest : List SignSeed) (r : Nat)
    (groups : ∀ z ∈ batch, z.group = 2^d)
    (sizes : ∀ z ∈ batch, z.rows.size = q+1) :
    batchRank e (q+1) h d batch ≤ finrank (ZMod 3)
      (nestedSpan (ZMod 3) q h weights (batch ++ rest) ((batch.map SignSeed.group).sum+r)) := by
  let seeds := batchFrames batch
  let χ := signCharacter q h d weights
  let v := fun a : Fin seeds.size × GraphColumn q h =>
    graphColumnVector (cyclicFrame 3 q h seeds[a.1.val]!) a.2
  have sz (j : Fin seeds.size) : seeds[j.val]!.size = q+1 := by
    have mem : seeds[j.val]! ∈ seeds := by
      rw [getElem!_pos seeds j.val j.isLt]
      exact Array.getElem_mem j.isLt
    change _ ∈ (batch.map SignSeed.rows).toArray at mem
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp (List.mem_toArray.mp mem)
    rw [← eq, sizes z hz]
  apply le_trans _ (Submodule.finrank_mono (batch_orbit_le batch rest r groups))
  rw [finrank_eq_sum_blocks χ _ (stable_orbitSpan χ (by decide : (2 : ZMod 3) ≠ 0) v)]
  let labels := Equiv.ofBijective _ (signLabel_bijective d)
  rw [← Equiv.sum_comp labels]
  unfold batchRank
  rw [List.sum_ofFn]
  apply Finset.sum_le_sum
  intro c _
  rw [map_orbitSpan_restrict]
  obtain ⟨idx,dim,_,hk,count⟩ := labelledBlock_sound χ (signLabel c) _
    (signRows_layout rowsOK c) (by decide : 3 < 2^32) parents hh seeds sz
  exact count.trans_le (Submodule.finrank_mono hk)

/-- Check only the first batch. No credit is given for later subgroups. -/
def Spec.checkNestedBatch (s : Spec) (e : Exterior) (d count target : Nat) : Bool :=
  match s.frames with
  | .nested w seeds =>
    let k := s.predDegree+1
    let batch := seeds.take count
    (s.prime == 3 && 0 < s.height && (batch.map SignSeed.group).sum ≤ s.order) &&
    batch.all (fun z => z.group == 2^d && z.rows.size == k) &&
    checkParents e k && checkSignRows e (k+s.height) k d w &&
    decide (target ≤ batchRank e k s.height d batch)
  | _ => false

theorem Spec.checkNestedBatch_sound (s : Spec) [Fact s.prime.Prime] (e : Exterior)
    (d count target : Nat) (ok : s.checkNestedBatch e d count target = true) :
    target ≤ (s.matrix.map (Int.castRingHom (ZMod s.prime))).rank := by
  unfold checkNestedBatch at ok
  split at ok
  · rename_i w seeds enc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨⟨prime, hh⟩, enough⟩, valid⟩, parents⟩, rows⟩, rank⟩ := ok
    rw [nested_matrix_rank s w seeds enc]
    rcases s with ⟨q,h,r,p,frames⟩
    change p = 3 at prime
    subst p
    have result := batchRank_le rows parents hh (seeds.take count) (seeds.drop count)
      (r-((seeds.take count).map SignSeed.group).sum)
      (fun z hz => (valid z hz).1) (fun z hz => (valid z hz).2)
    rw [List.take_append_drop, Nat.add_sub_of_le enough] at result
    exact rank.trans result
  · contradiction

/-- One step at any depth. The incoming maps can include all previous
quotients. The next level may merge any collection of character fibres. -/
theorem nestedSpan_projected_step {K D : Type} [Field K] (two : (2 : K) ≠ 0)
    {Y Z : (Fin d → Bool) → Type}
    [∀ c, AddCommGroup (Y c)] [∀ c, Module K (Y c)] [∀ c, FiniteDimensional K (Y c)]
    [∀ c, AddCommGroup (Z c)] [∀ c, Module K (Z c)]
    (weights : Array Nat) (seed : SignSeed) (rest : List SignSeed) (r : Nat)
    (group : seed.group = 2^d) (f : (Fin d → Bool) → D)
    (A : ∀ c, ({i // signCharacter q h d weights i = c} → K) →ₗ[K] Y c)
    (Q : ∀ c, Y c →ₗ[K] Z c)
    (localKer : ∀ c, (Q c).ker ≤ Submodule.span K (range
      (A c ∘ restrictBlock (signCharacter q h d weights) c ∘
        graphColumnVector (seedFrame K q h seed)))) :
    let χ := signCharacter q h d weights
    let next := assembleBlocks (f ∘ χ) (fun b =>
      coarsenBlock χ f b (fun c => (Q c).comp (A c)))
    (∑ c, finrank K (Q c).ker) + finrank K ((nestedSpan K q h weights rest r).map next) ≤
      finrank K ((nestedSpan K q h weights (seed :: rest) (seed.group+r)).map
        (assembleBlocks χ A)) := by
  intro χ next
  rw [nestedSpan_cons weights seed rest group]
  apply rank_add_projected_blocks χ f _ _ (stable_orbitSpan χ two _) A Q
  intro c
  rw [Submodule.map_comp, map_orbitSpan_restrict, Submodule.map_span, ← Set.range_comp]
  exact localKer c

end
end BDD.GeneralDegree.ArchivedMatrices
