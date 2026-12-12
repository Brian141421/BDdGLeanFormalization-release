module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.NestedBatch
public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicQuotient
public import BDdGLeanFormalization.Rank.NumericalReplay.NestedDescent
import Mathlib.Tactic

namespace BDD.GeneralDegree.ArchivedMatrices.SignDescent

@[expose] public section

open RankCertificate BDD.NumericalReplay BDD.NestedPilot Set Module

abbrev X (q h : Nat) := powersetCard (Fin (q+1+h)) (q+1) → ZMod 3
abbrev Maps (q h : Nat) {d : Nat} (B : SignLevel d) :=
  ∀ c, X q h →ₗ[ZMod 3] (Fin (B c).width → ZMod 3)

variable {q h d : Nat} {weights : Array Nat} {e : Exterior} {hh : 0 < h}
  {B : SignLevel d} {A : Maps q h B}

theorem withTable_eq {n : Nat} {α : Type} (f : Fin n → α) (run : (Fin n → α) → Nat) :
    withTable f run = run f := by
  simp [withTable]

/-- Every block sees only its own character fibre. The same incoming
linear map decodes every future frame, including its column signs. -/
structure Valid (e : Exterior) (weights : Array Nat) (hh : 0 < h) {B : SignLevel d}
    (A : Maps q h B) : Prop where
  localize : ∀ c (x y : X q h),
    (∀ i, signCharacter q h d weights i = signLabel c → x i = y i) → A c x = A c y
  size : ∀ c (f : Graph), f.size = q+1 →
    ((B c).columns (cofactors e 3 f)).size = (q+1)*h+1
  columns : ∀ c (f : Graph), f.size = q+1 → ∀ j : Fin ((q+1)*h+1),
    let x := ((B c).columns (cofactors e 3 f))[j.val]!
    Canonical 3 (B c).width x ∧
      decodePrime 3 (B c).width x = A c (signedGraphColumn 3 q h hh f j)

theorem initial_valid (ok : checkSignRows e (q+1+h) (q+1) d weights = true)
    (parents : checkParents e (q+1) = true) (hh : 0 < h) :
    ∃ A : Maps q h (initialLevel e (q+1) h d), Valid e weights hh A := by
  unfold initialLevel
  choose idx layout using fun c => signRows_layout ok c
  refine ⟨fun c => LinearMap.funLeft (ZMod 3) (ZMod 3) (fun b => (idx c b).val), ?_⟩
  constructor
  · intro c x y same
    exact funext fun b => same _ (idx c b).property
  · intro c f _
    simp [tangent]
  · intro c f size j
    have result := tangent_sound (by decide : 3 < 2^32) parents (layout c) f size hh j.val j.isLt
    refine ⟨result.1, ?_⟩
    funext b
    change decodePrime 3 _ (blockTangent e _ 3 q h f)[j.val]! b =
      signedGraphColumn 3 q h hh f j (idx c b).val
    rw [result.2 b]
    unfold signedGraphColumn
    split <;> rfl

theorem merge_valid {B : SignLevel (d+1)} {A : Maps q h B}
    (valid : Valid e weights hh A) (T : Submodule (ZMod 3) (X q h)) :
    ∃ M : Maps q h (mergeLevel B ((q+1)*h+1)), Valid e weights hh M ∧
      finrank (ZMod 3) (T.map (LinearMap.pi M)) ≤ finrank (ZMod 3) (T.map (LinearMap.pi A)) := by
  unfold mergeLevel
  let M := fun c : Fin (2^d) => appendLinear (A (lowChild c)) (A (highChild c))
  refine ⟨M, ?_, ?_⟩
  · constructor
    · intro c x y eq
      have lo : A (lowChild c) x = A (lowChild c) y := by
        apply valid.localize
        intro i hi
        apply eq
        exact congrArg (fun z : Fin (d+1) → Bool => fun b : Fin d => z b.castSucc) hi
      have high : A (highChild c) x = A (highChild c) y := by
        apply valid.localize
        intro i hi
        apply eq
        funext b
        exact (congrFun hi b.castSucc).trans (Nat.testBit_two_pow_add_gt b.isLt c.val)
      change Fin.append (A _ x) (A _ x) = Fin.append (A _ y) (A _ y)
      rw [lo,high]
    · intros
      simp [SignBlock.merge]
    · intro c f size j
      dsimp only [SignBlock.merge]
      rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]
      have l := valid.columns (lowChild c) f size j
      have r := valid.columns (highChild c) f size j
      obtain ⟨can,eq⟩ := canonical_append l.1 r.1
      rw [l.2,r.2] at eq
      exact ⟨can,eq⟩
  · let join := LinearMap.pi fun c : Fin (2^d) =>
      appendLinear (LinearMap.proj (R := ZMod 3) (φ := fun i => Fin (B i).width → ZMod 3) (lowChild c))
        (LinearMap.proj (highChild c))
    have le := Submodule.finrank_map_le join (T.map (LinearMap.pi A))
    rw [← Submodule.map_comp] at le
    exact le

theorem valid_after (valid : Valid e weights hh A)
    (P : Fin (2^d) → PrimeState) (S : Submodule (ZMod 3) (X q h))
    (sound : ∀ c, (P c).SoundAt (S.map (A c))) :
    let Q := fun c => (P c).quotientMap 3 (B c).width (sound c).dimension
    let B' := fun c => (B c).after (P c)
    Valid e weights hh (B := B') (fun c => (Q c).comp (A c)) := by
  intro Q B'
  constructor
  · intro c x y same
    exact congrArg (Q c) (valid.localize c x y same)
  · intro c f size
    simp [B', SignBlock.after, valid.size c f size]
  · intro c f size j
    have result := valid.columns c f size j
    have proj := PrimeState.project_decode (sound c) _ result.1
    rw [result.2] at proj
    let cols := (B c).columns (cofactors e 3 f)
    have hj : j.val < cols.size := by unfold cols; rw [valid.size c f size]; exact j.isLt
    have eq : ((B' c).columns (cofactors e 3 f))[j.val]! =
        (P c).project (P c).keep cols[j.val]! := by
      change (cols.map _)[j.val]! = _
      simp [getElem!_pos, hj]
    dsimp only
    rw [eq]
    exact proj

/-- Each column used to eliminate the next seed is a signed member of its
actual orbit. This statement remains true after any number of projections. -/
theorem pivot_sound (valid : Valid e weights hh A) (seed : SignSeed)
    (size : seed.rows.size = q+1) (c : Fin (2^d)) :
    let S := orbitSpan (signCharacter q h d weights) Finset.univ
      (graphColumnVector (seedFrame (ZMod 3) q h seed))
    (pivotLevel B (cofactors e 3 seed.rows) c).SoundAt (S.map (A c)) := by
  intro S
  unfold pivotLevel
  let cols := (B c).columns (cofactors e 3 seed.rows)
  have gen (col : GraphColumn q h) : graphColumnVector (seedFrame (ZMod 3) q h seed) col ∈ S := by
    apply Submodule.subset_span
    refine ⟨∅, Finset.empty_subset _, col, ?_⟩
    funext i
    simp [signAction]
  have entry (i : Fin cols.size) :=
    valid.columns c seed.rows size ⟨i.val, by rw [← valid.size c seed.rows size]; exact i.isLt⟩
  apply PrimeState.insertAll_sound (PrimeState.empty_soundAt _ (by decide)) cols
  · intro i
    have v := (entry i).1
    rwa [getElem!_pos cols i.val i.isLt] at v
  · intro i
    have v := (entry i).2
    rw [getElem!_pos cols i.val i.isLt] at v
    simp only [Fin.getElem_fin, v]
    apply Submodule.mem_map_of_mem
    unfold signedGraphColumn
    split
    · exact gen _
    · exact S.smul_mem _ (gen _)

theorem rank_step (valid : Valid e weights hh A)
    (P : Fin (2^d) → PrimeState) (S T : Submodule (ZMod 3) (X q h))
    (stable : ∀ c x, x ∈ S → blockProject (signCharacter q h d weights) c x ∈ S)
    (sound : ∀ c, (P c).SoundAt (S.map (A c))) :
    let Q := fun c => (P c).quotientMap 3 (B c).width (sound c).dimension
    (List.ofFn fun c => (P c).rank).sum +
      finrank (ZMod 3) (T.map (LinearMap.pi fun c => (Q c).comp (A c))) ≤
      finrank (ZMod 3) ((S ⊔ T : Submodule (ZMod 3) _).map (LinearMap.pi A)) := by
  intro Q
  let D := LinearMap.piMap Q
  let χ := signCharacter q h d weights
  have inside : D.ker ≤ S.map (LinearMap.pi A) := by
    intro y hy
    rw [← Finset.univ_sum_single y]
    apply Submodule.sum_mem
    intro c _
    have mem : y c ∈ (Q c).ker := LinearMap.mem_ker.mpr
      (congrFun (LinearMap.mem_ker.mp hy) c)
    have ker : (Q c).ker = (P c).pivotSpan 3 (B c).width :=
      PrimeState.quotientMap_ker (sound c)
    rw [ker] at mem
    obtain ⟨x,hx,eq⟩ := (sound c).pivotSpan_le mem
    refine ⟨blockProject χ (signLabel c) x, stable _ _ hx, ?_⟩
    funext b
    change A b (blockProject χ (signLabel c) x) = Pi.single (M := fun i => Fin (B i).width → ZMod 3) c (y c) b
    by_cases same : b = c
    · subst b
      rw [Pi.single_eq_same, ← eq]
      exact valid.localize _ _ _ (fun i hi => ite_eq_left hi)
    · rw [Pi.single_eq_of_ne same, ← map_zero (A b)]
      apply valid.localize
      intro i hi
      exact ite_eq_right (fun h => same ((signLabel_bijective d).injective (hi.symm.trans h)))
  have count : (List.ofFn fun c => (P c).rank).sum = finrank (ZMod 3) D.ker := by
    rw [List.sum_ofFn, finrank_ker_piMap]
    apply Finset.sum_congr rfl
    intro c _
    rw [show (Q c).ker = (P c).pivotSpan 3 (B c).width from PrimeState.quotientMap_ker (sound c)]
    exact (sound c).rank_eq_finrank_pivotSpan
  rw [count, Submodule.map_sup]
  change _ + finrank (ZMod 3) (T.map (D.comp (LinearMap.pi A))) ≤ _
  rw [Submodule.map_comp, ← finrank_sup_eq_of_ker]
  exact Submodule.finrank_mono (sup_le_sup_right inside _)

def seedData (seeds : List SignSeed) := seeds.map fun z => (z.group,z.rows)

theorem descent_le (fuel : Nat) (valid : Valid e weights hh A)
    (seeds : List SignSeed) (r : Nat) :
    descent e (q+1) h fuel d B (seedData seeds) r ≤
      finrank (ZMod 3) ((nestedSpan (ZMod 3) q h weights seeds r).map (LinearMap.pi A)) := by
  induction fuel generalizing d B A seeds r with
  | zero => simp [descent]
  | succ fuel ih =>
    cases seeds with
    | nil => simp [seedData, descent]
    | cons seed rest =>
      rw [show seedData (seed :: rest) = (seed.group,seed.rows)::seedData rest from rfl, descent.eq_def]
      dsimp only
      by_cases good : seed.group ≤ r ∧ seed.rows.size = q+1
      · rw [ite_eq_left good]
        by_cases group : seed.group = 2^d
        · rw [ite_eq_left group, withTable_eq, withTable_eq]
          let P := pivotLevel B (cofactors e 3 seed.rows)
          let S := orbitSpan (signCharacter q h d weights) Finset.univ
            (graphColumnVector (seedFrame (ZMod 3) q h seed))
          let T := nestedSpan (ZMod 3) q h weights rest (r-seed.group)
          have decomp : nestedSpan (ZMod 3) q h weights (seed::rest) r = S ⊔ T := by
            have eq := nestedSpan_cons (K := ZMod 3) (q := q) (h := h)
              weights seed rest group (r-seed.group)
            rwa [Nat.add_sub_of_le good.1] at eq
          rw [decomp]
          have sound := pivot_sound valid seed good.2
          have step := rank_step valid P S T
            (stable_orbitSpan _ (by decide : (2 : ZMod 3) ≠ 0) _) sound
          refine le_trans (Nat.add_le_add_left ?_ _) step
          unfold afterLevel
          exact ih (valid_after valid P S sound) rest (r-seed.group)
        · rw [ite_eq_right group]
          cases d with
          | zero => exact Nat.zero_le _
          | succ t =>
            obtain ⟨M,ok,le⟩ := merge_valid valid
              (nestedSpan (ZMod 3) q h weights (seed::rest) r)
            exact (ih ok (seed::rest) r).trans le
      · rw [ite_eq_right good]
        exact Nat.zero_le _

theorem nestedRank_le (ok : checkSignRows e (q+1+h) (q+1) d weights = true)
    (parents : checkParents e (q+1) = true) (hh : 0 < h) (seeds : List SignSeed) (r : Nat) :
    nestedRank e (q+1) h d (seedData seeds) r ≤
      finrank (ZMod 3) (nestedSpan (ZMod 3) q h weights seeds r) := by
  obtain ⟨A,valid⟩ := initial_valid ok parents hh
  exact (descent_le _ valid seeds r).trans (Submodule.finrank_map_le _ _)

end
end BDD.GeneralDegree.ArchivedMatrices.SignDescent
