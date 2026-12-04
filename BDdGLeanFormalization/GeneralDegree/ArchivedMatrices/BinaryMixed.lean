module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryOrdinary
public import BDdGLeanFormalization.Rank.NumericalReplay.MixedReplay

/-! # Exact binary matrix binding for the mixed cubic checks -/

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay BDD.Computations RankCertificate Set Trivector Trivector.Archived

private theorem leftMask_bit (j : Nat) : cubicLeftMask.testBit j = decide (j < 27) := by
  rw [cubicLeftMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private theorem rightMask_bit (j : Nat) : cubicRightMask.testBit j = decide (27 ≤ j ∧ j < 54) := by
  simp only [cubicRightMask, Nat.testBit_shiftLeft, leftMask_bit]
  by_cases h : 27 ≤ j
  · have eq : j - 27 < 27 ↔ j < 54 := by omega
    simp [h, eq]
  · simp [h]

private theorem mask_inter_iff (m b : Nat) :
    m &&& b ≠ 0 ↔ ∃ j, m.testBit j = true ∧ b.testBit j = true := by
  constructor
  · intro nonzero
    exact ⟨(m &&& b).log2, Bool.and_eq_true_iff.mp
      ((Nat.testBit_and ..) ▸ Nat.testBit_log2 nonzero)⟩
  · rintro ⟨j, hm, hb⟩ zero
    have hit : (m &&& b).testBit j = true := by simp [hm, hb]
    simp [zero] at hit

private theorem row_inter {n : Nat} (s : powersetCard (Fin n) 3)
    (m b : Nat) (code : m = exteriorMask (fun a => (powersetCard.ofFinEmbEquiv.symm s a).val)) :
    m &&& b ≠ 0 ↔ ∃ i ∈ s.val, b.testBit i.val = true := by
  rw [mask_inter_iff]
  have bits : m.bitIndices.toFinset =
      Finset.univ.image (fun a => (powersetCard.ofFinEmbEquiv.symm s a).val) := by
    rw [code, exteriorMask_bitIndices]
  simp only [← Nat.mem_bitIndices, ← List.mem_toFinset, bits, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨a,rfl⟩, hb⟩
    exact ⟨_, (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).1 ⟨a,rfl⟩, hb⟩
  · rintro ⟨i, hi, hb⟩
    obtain ⟨a, ha⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).2 hi
    exact ⟨i.val, ⟨a,congrArg Fin.val ha⟩, hb⟩

private theorem filteredRow_left {n : Nat} (s : powersetCard (Fin n) 3)
    (m : Nat) (code : m = exteriorMask (fun a => (powersetCard.ofFinEmbEquiv.symm s a).val))
    (keep : m &&& cubicLeftMask ≠ 0) : s ∈ keepF n := by
  simpa [leftMask_bit, keepF, inLeftBlock] using (row_inter s m _ code).mp keep

private theorem filteredRow_both {n : Nat} (s : powersetCard (Fin n) 3)
    (m : Nat) (code : m = exteriorMask (fun a => (powersetCard.ofFinEmbEquiv.symm s a).val))
    (left : m &&& cubicLeftMask ≠ 0) (right : m &&& cubicRightMask ≠ 0) : s ∈ keepB n := by
  refine ⟨filteredRow_left s m code left, ?_⟩
  simpa [rightMask_bit, inRightBlock] using (row_inter s m _ code).mp right

private theorem normalizeCubicRow_bit (word base i forbidden j : Nat) :
    (normalizeCubicRow word base i forbidden).testBit j =
      (!forbidden.testBit j &&
        (if base ≤ j ∧ j < base+3 then decide (j = base+i)
          else word.testBit j || decide (j = base+i))) := by
  unfold normalizeCubicRow
  rw [wedge_available_axis]
  have window : (7 <<< base).testBit j = decide (base ≤ j ∧ j < base+3) := by
    rw [Nat.testBit_shiftLeft, show (7:Nat) = 2^3-1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases h : base ≤ j
    · have eq : j-base < 3 ↔ j < base+3 := by omega
      simp [h, eq]
    · simp [h]
  rw [Nat.testBit_or, wedge_available_axis, window, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow]
  by_cases inside : base ≤ j ∧ j < base+3 <;> simp [inside, Bool.and_comm, eq_comm]

/-- The selected support and decoded points suffice to bind the mixed checker
to the intended restricted integer matrix. -/
private theorem checkMixedRank_sound {P : Type*} [Fintype P]
    {n : Nat} (both : Bool) (points : Array NumericalReplay.Frame) (target : Nat)
    (J : Set (powersetCard (Fin n) 3)) [Fintype J] (v : P → Trivector.Frame ℤ (Fin n))
    (point : Fin points.size → P)
    (matching : ∀ t i j, bitValue ((points[t.val]!)[i.val]!.testBit j.val) =
      (v (point t) i j : ZMod 2))
    (retained : ∀ (s : powersetCard (Fin n) 3) m,
      m = exteriorMask (fun a => (powersetCard.ofFinEmbEquiv.symm s a).val) →
      m ∈ mixedRows n both → s ∈ J)
    (accepted : checkMixedRank n both points target = true) :
    target ≤ ((restrictRows (J := J) (Trivector.frameMatrix v)).map (Int.castRingHom (ZMod 2))).rank := by
  let rows := mixedRows n both
  have checks : checkBinaryRows rows n 3 rows.size = true ∧
      target ≤ (binaryGraphRun rows 3 n points.size points false target).rank := by
    simpa only [checkMixedRank, Bool.and_eq_true, decide_eq_true_eq] using accepted
  obtain ⟨distinct, label, mask⟩ := checkBinaryRows_embedding rows n 3 rows.size checks.1
  let labelJ (j : Fin rows.size) : J := ⟨label j, retained (label j) rows[j.val]!
    (mask j) (by rw [getElem!_pos rows _ j.isLt]; exact Array.getElem_mem j.isLt)⟩
  have rank := binaryCubicRun_rank_le rows n points.size points target
    (Subtype.val : J → _) labelJ distinct mask
  let A := (restrictRows (J := J) (Trivector.frameMatrix v)).map (Int.castRingHom (ZMod 2))
  let cols (c : Fin points.size × (Fin 3 × Fin n)) := (point c.1,c.2)
  have he : (Trivector.frameMatrix (fun (t : Fin points.size) i (a : Fin n) =>
      bitValue ((points[t.val]!)[i.val]!.testBit a.val))).submatrix (Subtype.val : J → _) id =
        A.submatrix id cols := by
    ext j c : 1
    change _ = (Int.castRingHom (ZMod 2)) ((Trivector.frameMatrix v) j.val (cols c))
    simp only [Trivector.frameMatrix, Matrix.submatrix_apply, Matrix.of_apply, id_eq, RingHom.map_det]
    apply congrArg Matrix.det
    funext a b
    change (if a = c.2.1 then (if _ then 1 else 0) else
      bitValue ((points[c.1.val]!)[a.val]!.testBit _)) = _
    by_cases ha : a = c.2.1
    · simp [ha, cols]
    · simpa [ha, cols] using matching c.1 a (powersetCard.ofFinEmbEquiv.symm j.val b)
  rw [he] at rank
  exact checks.2.trans (rank.trans (Matrix.rank_submatrix_le A _ _))

private theorem left_filter {n m : Nat} (mem : m ∈ mixedRows n false) :
    m &&& cubicLeftMask ≠ 0 := by
  simpa [mixedRows] using (Array.mem_filter.mp mem).2

private theorem both_filter {n m : Nat} (mem : m ∈ mixedRows n true) :
    m &&& cubicLeftMask ≠ 0 ∧ m &&& cubicRightMask ≠ 0 := by
  simpa [mixedRows] using (Array.mem_filter.mp mem).2

private theorem normalizedCubicPoints_match {n r : Nat} {P : Type*}
    (allowed : P → Fin n → Prop) [DecidableRel allowed]
    (base index : P → Nat) (data : Array NumericalReplay.Frame)
    (base' index' forbidden : Nat → Nat) (point : Fin r → P)
    (baseEq : ∀ t : Fin r, base' t.val = base (point t))
    (indexEq : ∀ t : Fin r, index' t.val = index (point t))
    (forbid : ∀ (t : Fin r) (j : Fin n),
      (forbidden t.val).testBit j.val = false ↔ allowed (point t) j)
    (t : Fin r) (i : Fin 3) (j : Fin n) :
    bitValue (((normalizedCubicPoints r data base' index' forbidden)[t.val]!)[i.val]!.testBit j.val) =
      (archivedGraphFrame allowed base index data (point t) i j : ZMod 2) := by
  have eq : ((normalizedCubicPoints r data base' index' forbidden)[t.val]!)[i.val]! =
      normalizeCubicRow ((data[index' t.val]!)[i.val]!) (base' t.val) i.val (forbidden t.val) := by
    simp [normalizedCubicPoints, getElem!_pos, t.isLt, i.isLt]
  rw [eq, normalizeCubicRow_bit, baseEq, indexEq]
  by_cases ha : allowed (point t) j
  · have hf := (forbid t j).mpr ha
    simp only [hf, Bool.not_false, Bool.true_and]
    by_cases hc : base (point t) ≤ j.val ∧ j.val < base (point t)+3
    · by_cases eq : j.val = base (point t)+i.val <;>
        simp [hc, eq, bitValue, archivedGraphFrame, ha]
    · have ne : j.val ≠ base (point t)+i.val := by have := i.isLt; omega
      cases hbit : ((data[index (point t)]!)[i.val]!).testBit j.val <;>
        simp [hc, ne, bitValue, archivedGraphFrame, archivedBitFrame, ha, hbit]
  · have hf : (forbidden t.val).testBit j.val = true := by
      cases h : (forbidden t.val).testBit j.val
      · exact (ha ((forbid t j).mp h)).elim
      · rfl
    simp [hf, bitValue, archivedGraphFrame, ha]

private theorem mixedPoints_size (n e : Nat) :
    (mixedPoints n e).size = insideCount n e + freeCount n := by
  simp only [mixedPoints, normalizedCubicPoints, Array.size_ofFn]
  rfl

private theorem mixedPoints_match (n : Nat) (e : Fin 2)
    (t : Fin (mixedPoints n e.val).size) (i : Fin 3) (j : Fin n) :
    bitValue (((mixedPoints n e.val)[t.val]!)[i.val]!.testBit j.val) =
      (archivedGraphFrame (fAllowed n e.val) oneBlockBase oneBlockIndex
        (ArchivedCubicData.oneBlock[n-31]!)
        (finSumFinEquiv.symm (Fin.cast (mixedPoints_size n e.val) t)) i j : ZMod 2) := by
  let l := cubicInside n
  let f := freeCount n
  let base (t : Nat) := if t < l+e.val then 27 else 0
  let index (t : Nat) := if l ≤ t && t < l+e.val then l+f else if l+e.val ≤ t then t-e.val else t
  let forbidden (t : Nat) := if t < l+e.val then cubicLeftMask else 0
  let point : Fin (insideCount n e.val+f) → FPoints n e.val := finSumFinEquiv.symm
  have zeroCount : insideCount n 0 = l := Nat.add_zero _
  have count : insideCount n e.val = l+e.val := rfl
  have pointParameters (t : Fin (insideCount n e.val+f)) :
      base t.val = oneBlockBase (point t) ∧ index t.val = oneBlockIndex (point t) ∧
      ∀ a : Fin n, (forbidden t.val).testBit a.val = false ↔ fAllowed n e.val (point t) a := by
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective t
    have apply_point : point (finSumFinEquiv p) = p := finSumFinEquiv.symm_apply_apply p
    rw [apply_point]
    rcases p with p | p
    · have hp : p.val < l+e.val := count ▸ p.isLt
      by_cases inside : p.val < l
      · have rest : ¬ l ≤ p.val := by omega
        have rest' : ¬ l+e.val ≤ p.val := by omega
        simp [base, index, forbidden, oneBlockBase, oneBlockIndex, zeroCount, hp, inside, rest,
          rest', leftMask_bit, fAllowed, inLeftBlock]
      · have ge : l ≤ p.val := Nat.le_of_not_gt inside
        simp [base, index, forbidden, oneBlockBase, oneBlockIndex, zeroCount, hp, inside, ge,
          leftMask_bit, fAllowed, inLeftBlock, f]
    · have ge : l+e.val ≤ insideCount n e.val+p.val := by omega
      have notLt : ¬ insideCount n e.val+p.val < l+e.val := by omega
      have value : insideCount n e.val+p.val-e.val = l+p.val := by omega
      simp [base, index, forbidden, oneBlockBase, oneBlockIndex, zeroCount, ge, notLt,
        value, fAllowed]
  exact normalizedCubicPoints_match (fAllowed n e.val) oneBlockBase oneBlockIndex _
    base index forbidden point (fun t => (pointParameters t).1)
    (fun t => (pointParameters t).2.1) (fun t => (pointParameters t).2.2)
    (Fin.cast (mixedPoints_size n e.val) t) i j

private theorem monitoredPoints_size : monitoredPoints.size = 161 := by
  simp [monitoredPoints, normalizedCubicPoints]

private theorem monitoredPoints_match (t : Fin monitoredPoints.size) (i : Fin 3) (j : Fin 54) :
    let point : Fin 161 ≃ BPoints 54 :=
      (@finSumFinEquiv 40 (40+81)).symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin 40)) (@finSumFinEquiv 40 81).symm)
    bitValue ((monitoredPoints[t.val]!)[i.val]!.testBit j.val) =
      (archivedGraphFrame (bAllowed 54) monitoredBase monitoredIndex ArchivedCubicData.monitored
        (point (Fin.cast monitoredPoints_size t)) i j : ZMod 2) := by
  let point : Fin 161 ≃ BPoints 54 :=
    (@finSumFinEquiv 40 (40+81)).symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin 40)) (@finSumFinEquiv 40 81).symm)
  let base (t : Nat) := if t < 40 then 27 else 0
  let forbidden (t : Nat) := if t < 40 then cubicLeftMask else if t < 80 then cubicRightMask else 0
  have pointParameters (t : Fin 161) :
      base t.val = monitoredBase (point t) ∧ t.val = monitoredIndex (point t) ∧
      ∀ a : Fin 54, (forbidden t.val).testBit a.val = false ↔ bAllowed 54 (point t) a := by
    obtain ⟨p,rfl⟩ := point.symm.surjective t
    rw [point.apply_symm_apply]
    rcases p with p | (p | p)
    · have value : (point.symm (.inl p)).val = p.val := rfl
      have h : p.val < 40 := p.isLt
      simp [value, base, forbidden, h, monitoredBase, monitoredIndex, bAllowed,
        leftMask_bit, inLeftBlock]
    · have value : (point.symm (.inr (.inl p))).val = 40+p.val := rfl
      have h : 40+p.val < 80 := by have hp : p.val < 40 := p.isLt; omega
      have h' : ¬ 40+p.val < 40 := by omega
      simp [value, base, forbidden, h, h', monitoredBase, monitoredIndex, bAllowed,
        rightMask_bit, inRightBlock]
    · have value : (point.symm (.inr (.inr p))).val = 80+p.val := by
        change 40+(40+p.val) = 80+p.val
        omega
      have h : ¬ 80+p.val < 80 := by omega
      have h' : ¬ 80+p.val < 40 := by omega
      simp [value, base, forbidden, h, h', monitoredBase, monitoredIndex, bAllowed]
  exact normalizedCubicPoints_match (bAllowed 54) monitoredBase monitoredIndex _
    base id forbidden point (fun t => (pointParameters t).1)
    (fun t => (pointParameters t).2.1) (fun t => (pointParameters t).2.2)
    (Fin.cast monitoredPoints_size t) i j

private theorem rowCount_on_band (n : Nat) (hi : n ≤ 57) :
    ordinaryRowCount n = M n := by
  have all : (List.range 58).all (fun n => decide (ordinaryRowCount n = M n)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all n (List.mem_range.mpr (by omega)))

/-- Acceptance supplies the exact mixed one-block rank proposition in the registry. -/
theorem checkOneBlock_sound {n : Nat} (e : Fin 2) (hi : n ≤ 57)
    (accepted : checkOneBlock n e.val = true) :
    (if e.val = 0 then W n-H n else W n) ≤ (oneBlockMatrix n e).rank := by
  have htarget :
      (if e.val == 0 then ordinaryRowCount n - ordinaryRowCount (n-27) - ((9*n*n-3*n)/2+5)%81
        else ordinaryRowCount n - ordinaryRowCount (n-27)) =
      (if e.val = 0 then W n-H n else W n) := by
    rw [rowCount_on_band n hi, rowCount_on_band (n-27) (by omega)]
    simp [W, H, A]
  have ok : checkMixedRank n false (mixedPoints n e.val) (if e.val = 0 then W n-H n else W n) = true := by
    unfold checkOneBlock at accepted
    rw [← htarget]
    exact accepted
  exact checkMixedRank_sound false _ _ (keepF n) _ 
    (fun t => finSumFinEquiv.symm (Fin.cast (mixedPoints_size n e.val) t))
    (mixedPoints_match n e) (fun s m code mem => filteredRow_left s m code (left_filter mem)) ok

/-- Acceptance supplies the monitored two-block rank proposition. -/
theorem checkMonitored_sound (accepted : checkMixedRank 54 true monitoredPoints 18954 = true) :
    18954 ≤ monitoredMatrix.rank := by
  let point : Fin 161 ≃ BPoints 54 :=
    (@finSumFinEquiv 40 (40+81)).symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin 40)) (@finSumFinEquiv 40 81).symm)
  exact checkMixedRank_sound true _ _ (keepB 54) _
    (fun t => point (Fin.cast monitoredPoints_size t)) monitoredPoints_match
    (fun s m code mem => filteredRow_both s m code (both_filter mem).1 (both_filter mem).2)
    accepted

/-- Identify the original cubic mixed and monitored keys. -/
def CubicKey.isMixed : CubicKey → Bool
  | .mixed _ _ | .monitored => true
  | _ => false

/-- The Boolean boundary for the mixed cubic archive. -/
def checkMixedArchive : Bool :=
  checkMixedRank 54 true monitoredPoints 18954 && (List.range' 31 27).all
    (fun n => checkOneBlock n 0 && checkOneBlock n 1)

theorem checkMixedArchive_sound (accepted : checkMixedArchive = true)
    (key : CubicKey) (used : CubicKey.isMixed key = true) : cubicRankOK key := by
  obtain ⟨monitor, blocks⟩ := Bool.and_eq_true_iff.mp accepted
  cases key with
  | monitored => exact checkMonitored_sound monitor
  | mixed i e =>
    let n := i.val+31
    have mem : n ∈ List.range' 31 27 := by have := i.isLt; simp [n]; omega
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp blocks n mem)
    have bound : n ≤ 57 := by have := i.isLt; dsimp [n]; omega
    have ok : checkOneBlock n e.val = true := by
      fin_cases e
      · exact lo
      · exact hi
    exact checkOneBlock_sound e bound ok
  | _ => simp [CubicKey.isMixed] at used

end
end BDD.GeneralDegree.ArchivedMatrices
