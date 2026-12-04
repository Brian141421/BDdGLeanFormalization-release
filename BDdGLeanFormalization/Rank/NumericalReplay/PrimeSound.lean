module

public import BDdGLeanFormalization.Rank.NumericalReplay.Prime
public import BDdGLeanFormalization.Rank.Elimination
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Soundness of the odd-characteristic dense arithmetic -/

namespace BDD.NumericalReplay

@[expose] public section

private theorem powModAux_cast (p fuel e a acc : Nat) (bound : e < 2 ^ fuel) :
    (powModAux p fuel e a acc : ZMod p) = (acc : ZMod p) * (a : ZMod p) ^ e := by
  induction fuel generalizing e a acc with
  | zero =>
    have : e = 0 := by omega
    subst e
    simp [powModAux]
  | succ fuel ih =>
    have hdiv : e/2 < 2 ^ fuel := by rw [pow_succ] at bound; omega
    have eparts : e = 2*(e/2)+e%2 := by omega
    have square : ((a*a%p : Nat) : ZMod p) = (a : ZMod p)^2 := by
      rw [ZMod.natCast_mod, Nat.cast_mul, pow_two]
    have power : (a : ZMod p)^e = ((a : ZMod p)^2)^(e/2) * (a : ZMod p)^(e%2) := by
      conv_lhs => rw [eparts]
      rw [pow_add, pow_mul]
    rw [powModAux, ih _ _ _ hdiv, square, power]
    by_cases h : e%2 = 0
    · simp [h]
    · have h' : e%2 = 1 := by omega
      simp only [beq_iff_eq, ite_false, h', Nat.one_ne_zero, ZMod.natCast_mod,
        Nat.cast_mul, pow_one]
      ring

/-- The runtime exponentiation computes the field power after decoding its residue. -/
theorem powMod_cast (p a e : Nat) :
    (powMod a e p : ZMod p) = (a : ZMod p)^e := by
  rw [powMod, powModAux_cast _ _ _ _ _ Nat.lt_log2_self, ZMod.natCast_mod, Nat.cast_one, one_mul]

theorem powMod_inverse (p a : Nat) [Fact p.Prime] (nonzero : (a : ZMod p) ≠ 0) :
    (powMod a (p-2) p : ZMod p) = (a : ZMod p)⁻¹ := by
  apply (mul_eq_one_iff_eq_inv₀ nonzero).mp
  rw [powMod_cast, ← pow_succ, show p-2+1 = p-1 from by have := (Fact.out : p.Prime).two_le; omega]
  exact ZMod.pow_card_sub_one_eq_one nonzero

/-- The update retains the array shape and applies the supplied function
precisely on the indicated interval. -/
theorem updateSuffix_spec (f : Nat → UInt32 → UInt32) (start fuel : Nat) (x : Dense) :
    (updateSuffix f start fuel x).size = x.size ∧
      ∀ j < x.size, (updateSuffix f start fuel x)[j]! =
        if start ≤ j ∧ j < start+fuel then f j x[j]! else x[j]! := by
  induction fuel generalizing start x with
  | zero => simp [updateSuffix]
  | succ fuel ih =>
    rw [updateSuffix]
    split
    · rename_i h
      let y := x.set start (f start x[start]) h
      obtain ⟨size, coords⟩ := ih (start+1) y
      have hy : y.size = x.size := by simp [y]
      refine ⟨size.trans hy, fun j hj => ?_⟩
      change (updateSuffix f (start+1) fuel y)[j]! = _
      rw [coords j (hy ▸ hj)]
      by_cases candidates : start+1 ≤ j ∧ j < start+1+fuel
      · have inside : start ≤ j ∧ j < start+(fuel+1) := by omega
        have hne : start ≠ j := by omega
        have get : y[j]! = x[j]! := by
          simp [y, getElem!_pos, hj, hne]
        simp [candidates, inside, get]
      · by_cases eq : j = start
        · subst j
          simp [y, getElem!_pos, h]
        · have outside : ¬(start ≤ j ∧ j < start+(fuel+1)) := by omega
          rw [ite_eq_right candidates, ite_eq_right outside]
          simp [y, getElem!_pos, hj, Ne.symm eq]
    · rename_i h
      refine ⟨rfl, fun j hj => ?_⟩
      have outside : ¬(start ≤ j ∧ j < start+(fuel+1)) := by omega
      simp [outside]

private theorem bounded_update {b x a y : Nat} (hx : x ≤ b) (ha : a ≤ b) (hy : y ≤ b) :
    x + a*y ≤ b + b*b :=
  Nat.add_le_add hx (Nat.mul_le_mul ha hy)

private theorem small_update_toNat (p a x y : UInt32) (small : p < 65536)
    (hx : x.toNat < p.toNat) (ha : a.toNat ≤ p.toNat) (hy : y.toNat < p.toNat) :
    ((x + a*y)%p).toNat = (x.toNat + a.toNat*y.toNat)%p.toNat := by
  have hp : p.toNat ≤ 65535 := by
    have := UInt32.lt_iff_toNat_lt.mp small
    change p.toNat < 65536 at this
    omega
  have hsum : x.toNat + a.toNat*y.toNat < 2^32 :=
    (bounded_update (hx.le.trans hp) (ha.trans hp) (hy.le.trans hp)).trans_lt (by decide)
  rw [UInt32.toNat_mod, UInt32.toNat_add, UInt32.toNat_mul, Nat.mod_eq_of_lt (by omega : a.toNat*y.toNat < 2^32),
    Nat.mod_eq_of_lt hsum]

private theorem wide_update_toNat (p a x y : UInt32)
    (hx : x.toNat < p.toNat) (ha : a.toNat ≤ p.toNat) (hy : y.toNat < p.toNat) :
    (((x.toUInt64 + a.toUInt64*y.toUInt64)%p.toUInt64).toUInt32).toNat =
      (x.toNat + a.toNat*y.toNat)%p.toNat := by
  have hp : p.toNat ≤ 4294967295 := by have := p.toNat_lt; omega
  have hsum : x.toNat + a.toNat*y.toNat < 2^64 :=
    (bounded_update (hx.le.trans hp) (ha.trans hp) (hy.le.trans hp)).trans_lt (by decide)
  have hp0 : 0 < p.toNat := by omega
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_mul,
    UInt32.toNat_toUInt64]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat*y.toNat < 2^64), Nat.mod_eq_of_lt hsum,
    Nat.mod_eq_of_lt ((Nat.mod_lt _ hp0).trans p.toNat_lt)]

/-- A dense array has the declared length and holds canonical field elements. -/
def Canonical (p n : Nat) (x : Dense) : Prop :=
  x.size = n ∧ ∀ j < n, x[j]!.toNat < p

def decodePrime (p n : Nat) (x : Dense) : Fin n → ZMod p :=
  fun i => x[i.val]!.toNat

/-- The optimized subtraction agrees coordinatewise with the modular update. -/
theorem reduce_spec (p a : UInt32) (x pivot : Dense) (i n : Nat)
    (hx : Canonical p.toNat n x) (hy : Canonical p.toNat n pivot) (ha : a.toNat ≤ p.toNat) :
    Canonical p.toNat n (reduce p a x pivot i) ∧
      ∀ j < n, (reduce p a x pivot i)[j]!.toNat =
        if i ≤ j then (x[j]!.toNat + (p.toNat-a.toNat)*pivot[j]!.toNat)%p.toNat else x[j]!.toNat := by
  have ha' : a ≤ p := UInt32.le_iff_toNat_le.mpr ha
  have scale : (p-a).toNat = p.toNat-a.toNat := UInt32.toNat_sub_of_le p a ha'
  have scaleLe : (p-a).toNat ≤ p.toNat := by omega
  have size : pivot.size = x.size := hy.1.trans hx.1.symm
  have coords (f : Nat → UInt32 → UInt32) (j : Nat) (hj : j < n) :
      (updateSuffix f i (min (x.size-i) (pivot.size-i)) x)[j]! =
        if i ≤ j then f j x[j]! else x[j]! := by
    rw [(updateSuffix_spec f i _ x).2 j (hx.1.symm ▸ hj)]
    have ends : j < i+min (x.size-i) (pivot.size-i) := by
      rw [size, min_self, hx.1]
      omega
    simp [ends]
  have dims : (reduce p a x pivot i).size = n := by
    unfold reduce
    split
    · rw [reduceSmall, (updateSuffix_spec _ _ _ _).1, hx.1]
    · rw [reduceWide, (updateSuffix_spec _ _ _ _).1, hx.1]
  have vals : ∀ j < n, (reduce p a x pivot i)[j]!.toNat =
      if i ≤ j then (x[j]!.toNat + (p.toNat-a.toNat)*pivot[j]!.toNat)%p.toNat else x[j]!.toNat := by
    intro j hj
    unfold reduce
    split
    · rename_i small
      rw [reduceSmall, coords _ j hj]
      split
      · rw [small_update_toNat p (p-a) _ _ small (hx.2 j hj) scaleLe (hy.2 j hj), scale]
      · rfl
    · rw [reduceWide, coords _ j hj]
      split
      · rw [wide_update_toNat p (p-a) _ _ (hx.2 j hj) scaleLe (hy.2 j hj), scale]
      · rfl
  refine ⟨⟨dims, fun j hj => ?_⟩, vals⟩
  rw [vals j hj]
  split
  · exact Nat.mod_lt _ (Nat.zero_lt_of_lt (hx.2 j hj))
  · exact hx.2 j hj

theorem normalize_spec (p n inv i : Nat) (x : Dense) (hp : 0 < p) (hword : p ≤ 2^32)
    (hx : Canonical p n x) :
    Canonical p n (normalize p inv i x) ∧
      ∀ j < n, (normalize p inv i x)[j]!.toNat =
        if i ≤ j then x[j]!.toNat*inv%p else x[j]!.toNat := by
  obtain ⟨len, coords⟩ := updateSuffix_spec (fun _ v => ((v.toNat*inv)%p).toUInt32) i (x.size-i) x
  have values (j : Nat) (hj : j < n) :
      (normalize p inv i x)[j]!.toNat =
        if i ≤ j then x[j]!.toNat*inv%p else x[j]!.toNat := by
    unfold normalize
    rw [coords j (hx.1.symm ▸ hj)]
    have hi : j < i+(x.size-i) := by rw [hx.1]; omega
    simp only [hi, and_true]
    split
    · exact Nat.mod_eq_of_lt ((Nat.mod_lt _ hp).trans_le hword)
    · rfl
  refine ⟨⟨len.trans hx.1, fun j hj => ?_⟩, values⟩
  rw [values j hj]
  split
  · exact Nat.mod_lt _ hp
  · exact hx.2 j hj

theorem decodePrime_eq_zero_iff {p n : Nat} {x : Dense} (h : Canonical p n x) (j : Fin n) :
    decodePrime p n x j = 0 ↔ x[j.val]! = 0 := by
  constructor
  · intro eq
    have := congrArg ZMod.val eq
    rw [decodePrime, ZMod.val_natCast_of_lt (h.2 _ j.isLt), ZMod.val_zero] at this
    exact UInt32.toNat_inj.mp (this.trans UInt32.toNat_zero.symm)
  · intro eq
    simp [decodePrime, eq]

theorem reduce_clear {p n : Nat} [Fact p.Prime] (word : UInt32) (hp : word.toNat = p)
    (x pivot : Dense) (i : Fin n)
    (hx : Canonical p n x) (hy : Canonical p n pivot) (one : decodePrime p n pivot i = 1)
    (earlier : ∀ j : Fin n, j < i → decodePrime p n pivot j = 0) :
    Canonical p n (reduce word x[i.val]! x pivot i.val) ∧
      decodePrime p n (reduce word x[i.val]! x pivot i.val) =
        RankCertificate.clear (decodePrime p n pivot) i (decodePrime p n x) := by
  obtain ⟨valid, coord⟩ := reduce_spec word x[i.val]! x pivot i.val n
    (hp.symm ▸ hx) (hp.symm ▸ hy) (hp.symm ▸ (hx.2 _ i.isLt).le)
  refine ⟨hp ▸ valid, ?_⟩
  funext j
  rw [RankCertificate.clear_apply, one, inv_one, one_mul]
  change ((reduce word x[i.val]! x pivot i.val)[j.val]!.toNat : ZMod p) =
    (x[j.val]!.toNat : ZMod p) - (x[i.val]!.toNat : ZMod p) * (pivot[j.val]!.toNat : ZMod p)
  rw [coord _ j.isLt, hp]
  by_cases le : i ≤ j
  · have le' : i.val ≤ j.val := le
    rw [ite_eq_left le', ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (hx.2 _ i.isLt).le, ZMod.natCast_self, zero_sub, neg_mul, sub_eq_add_neg]
  · have le' : ¬ i.val ≤ j.val := le
    have zero := earlier j (lt_of_not_ge le)
    change (pivot[j.val]!.toNat : ZMod p) = 0 at zero
    rw [ite_eq_right le', zero, mul_zero, sub_zero]

theorem normalize_pivot {p n : Nat} [Fact p.Prime] (hword : p ≤ 2^32)
    (x : Dense) (i : Fin n) (hx : Canonical p n x) (nonzero : x[i.val]! ≠ 0)
    (earlier : ∀ j : Fin n, j < i → decodePrime p n x j = 0) :
    let inv := powMod x[i.val]!.toNat (p-2) p
    Canonical p n (normalize p inv i.val x) ∧
    decodePrime p n (normalize p inv i.val x) = (decodePrime p n x i)⁻¹ • decodePrime p n x := by
  dsimp only
  have hp := (Fact.out : p.Prime).pos
  have hi := fun h => nonzero ((decodePrime_eq_zero_iff hx i).mp h)
  obtain ⟨valid, coord⟩ := normalize_spec p n (powMod x[i.val]!.toNat (p-2) p) i.val x hp hword hx
  refine ⟨valid, ?_⟩
  funext j
  change ((normalize p _ i.val x)[j.val]!.toNat : ZMod p) =
    (decodePrime p n x i)⁻¹ * decodePrime p n x j
  rw [coord _ j.isLt]
  by_cases le : i ≤ j
  · have le' : i.val ≤ j.val := le
    rw [ite_eq_left le', ZMod.natCast_mod, Nat.cast_mul, powMod_inverse p _ hi, mul_comm]
    rfl
  · have le' : ¬ i.val ≤ j.val := le
    rw [ite_eq_right le', earlier j (lt_of_not_ge le), mul_zero]
    exact earlier j (lt_of_not_ge le)

section PivotTable

variable {p n : Nat} [Fact p.Prime]

def PrimeState.occupied (s : PrimeState) (n : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s.pivots[i.val]!.isEmpty = false)

theorem PrimeState.mem_occupied {s : PrimeState} {i : Fin n} :
    i ∈ s.occupied n ↔ s.pivots[i.val]!.isEmpty = false := by simp [PrimeState.occupied]

/-- Every stored pivot is normalized, with zeros at all earlier coordinates.
Its vector belongs to the prescribed span. -/
structure PrimeState.SoundAt (s : PrimeState) (S : Submodule (ZMod p) (Fin n → ZMod p)) : Prop where
  modulus : s.prime.toNat = p
  dimension : s.size = n
  table : s.pivots.size = n
  count : s.rank = (s.occupied n).card
  pivot : ∀ i ∈ s.occupied n, Canonical p n s.pivots[i.val]! ∧
    decodePrime p n s.pivots[i.val]! ∈ S ∧ decodePrime p n s.pivots[i.val]! i = 1 ∧
    ∀ j : Fin n, j < i → decodePrime p n s.pivots[i.val]! j = 0

theorem PrimeState.empty_soundAt (S : Submodule (ZMod p) (Fin n → ZMod p)) (hp : p < 2^32) :
    (PrimeState.empty n p).SoundAt S := by
  have empty : (PrimeState.empty n p).occupied n = ∅ := by
    ext i
    simp [PrimeState.mem_occupied, PrimeState.empty, i.isLt]
  refine ⟨?_, rfl, by simp [PrimeState.empty], ?_, ?_⟩
  · exact Nat.mod_eq_of_lt hp
  · change 0 = ((PrimeState.empty n p).occupied n).card
    rw [empty, Finset.card_empty]
  · simp [empty]

private theorem PrimeState.store_sound {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S)
    (i : Fin n) (available : s.pivots[i.val]!.isEmpty = true) (x : Dense)
    (hx : Canonical p n x) (belongs : decodePrime p n x ∈ S)
    (one : decodePrime p n x i = 1)
    (earlier : ∀ j : Fin n, j < i → decodePrime p n x j = 0) :
    ({s with pivots := s.pivots.set! i.val x, rank := s.rank+1} : PrimeState).SoundAt S := by
  let next : PrimeState := {s with pivots := s.pivots.set! i.val x, rank := s.rank+1}
  have bound : i.val < s.pivots.size := by rw [hs.table]; exact i.isLt
  have self : next.pivots[i.val]! = x := Array.getElem!_set!_self _ _ _ bound
  have other (j : Fin n) (ne : j ≠ i) : next.pivots[j.val]! = s.pivots[j.val]! :=
    Array.getElem!_set!_ne _ _ _ _ (fun h => ne (Fin.ext h.symm))
  have filling : x.isEmpty = false := by
    cases empty : x.isEmpty
    · rfl
    · have hzero : x = #[] := Array.empty_of_isEmpty empty
      have hn := i.isLt
      have len := hx.1
      simp [hzero] at len
      omega
  have new : next.occupied n = Insert.insert i (s.occupied n) := by
    ext j
    rw [Finset.mem_insert, PrimeState.mem_occupied]
    by_cases eq : j = i
    · subst j
      simp [self, filling]
    · rw [other _ eq]
      simp only [eq, false_or, PrimeState.mem_occupied]
  have unused : i ∉ s.occupied n := by simp [PrimeState.mem_occupied, available]
  change next.SoundAt S
  refine ⟨hs.modulus, hs.dimension, by simp [next, hs.table], ?_, ?_⟩
  · change s.rank+1 = (next.occupied n).card
    rw [new, Finset.card_insert_of_notMem unused, hs.count]
  · intro j occ
    rw [new, Finset.mem_insert] at occ
    rcases occ with rfl | old
    · rw [self]
      exact ⟨hx, belongs, one, earlier⟩
    · have ne : j ≠ i := fun e => unused (e ▸ old)
      rw [other _ ne]
      exact hs.pivot j old

private theorem PrimeState.insertFrom_sound {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S)
    (i fuel : Nat) (bound : i+fuel ≤ n) (x : Dense) (hx : Canonical p n x)
    (belongs : decodePrime p n x ∈ S)
    (earlier : ∀ j : Fin n, j.val < i → decodePrime p n x j = 0) :
    (s.insertFrom i fuel x).SoundAt S := by
  induction fuel generalizing i x with
  | zero => exact hs
  | succ fuel ih =>
    let j : Fin n := ⟨i, by omega⟩
    rw [PrimeState.insertFrom]
    split
    · rename_i zero
      apply ih (i+1) (by omega) x hx belongs
      intro k hk
      by_cases lt : k.val < i
      · exact earlier k lt
      · have eq : k = j := Fin.ext (by dsimp [j]; omega)
        rw [eq]
        exact (decodePrime_eq_zero_iff hx j).2 (beq_iff_eq.mp zero)
    · rename_i nonzero
      dsimp only
      split
      · rename_i available
        have nz : x[i]! ≠ 0 := fun h => nonzero (beq_iff_eq.mpr h)
        have fits : p ≤ 2^32 := (hs.modulus ▸ s.prime.toNat_lt).le
        obtain ⟨valid, normalized⟩ := normalize_pivot fits x j hx nz earlier
        have pivotNZ : decodePrime p n x j ≠ 0 :=
          fun eq => nz ((decodePrime_eq_zero_iff hx j).1 eq)
        rw [hs.modulus]
        apply PrimeState.store_sound hs j available _ valid
        · rw [normalized]
          exact S.smul_mem _ belongs
        · rw [normalized]
          exact inv_mul_cancel₀ pivotNZ
        · intro k hk
          rw [normalized, Pi.smul_apply, earlier k hk, smul_zero]
      · rename_i occupied
        let v := s.pivots[i]!
        have occ : j ∈ s.occupied n := (PrimeState.mem_occupied).2 (Bool.eq_false_iff.mpr occupied)
        obtain ⟨hv, mem, one, leading⟩ := hs.pivot j occ
        obtain ⟨valid, clear⟩ := reduce_clear s.prime hs.modulus x v j hx hv one leading
        apply ih (i+1) (by omega) _ valid
        · rw [clear]
          change decodePrime p n x - decodePrime p n x j •
            ((decodePrime p n v j)⁻¹ • decodePrime p n v) ∈ S
          exact S.sub_mem belongs (S.smul_mem _ (S.smul_mem _ mem))
        · intro k hk
          rw [clear]
          by_cases lt : k.val < i
          · have zero : decodePrime p n v k = 0 := leading k lt
            rw [RankCertificate.clear_apply, earlier k lt, zero, mul_zero, mul_zero, sub_zero]
          · have eq : k = j := Fin.ext (by dsimp [j]; omega)
            rw [eq]
            exact RankCertificate.clear_pivot _ _ _ (by rw [one]; exact one_ne_zero)

/-- Inserting a column preserves the normalized echelon basis in its span. -/
theorem PrimeState.insert_sound {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S)
    (x : Dense) (hx : Canonical p n x) (belongs : decodePrime p n x ∈ S) :
    (s.insert x).SoundAt S := by
  exact PrimeState.insertFrom_sound hs 0 s.size (by rw [hs.dimension]; simp) x hx belongs
    (fun j hj => False.elim (Nat.not_lt_zero j.val hj))

def PrimeState.pivotSpan (s : PrimeState) (p n : Nat) [Fact p.Prime] :
    Submodule (ZMod p) (Fin n → ZMod p) :=
  Submodule.span (ZMod p) (Set.range (fun i : s.occupied n => decodePrime p n s.pivots[i.val.val]!))

theorem PrimeState.SoundAt.pivotSpan_le {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S) :
    s.pivotSpan p n ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (hs.pivot _ i.property).2.1

/-- Occupied positions index a basis of the computed pivot space. -/
theorem PrimeState.SoundAt.rank_eq_finrank_pivotSpan {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S) :
    s.rank = Module.finrank (ZMod p) (s.pivotSpan p n) := by
  classical
  let I := {i // i ∈ s.occupied n}
  let v (i : I) := decodePrime p n s.pivots[i.val.val]!
  let A : Matrix I I (ZMod p) := fun i j => v j i.val
  have diagonal (i : I) : A i i = 1 := (hs.pivot _ i.property).2.2.1
  have lower : A.IsLowerTriangular := by
    intro i j hij
    exact (hs.pivot _ j.property).2.2.2 i.val hij
  have det : A.det ≠ 0 := by
    simp [Matrix.det_of_isLowerTriangular _ lower, diagonal]
  let restrict : (Fin n → ZMod p) →ₗ[ZMod p] (I → ZMod p) :=
    LinearMap.funLeft (ZMod p) (ZMod p) Subtype.val
  have independent : LinearIndependent (ZMod p) v :=
    LinearIndependent.of_comp restrict (Matrix.linearIndependent_cols_of_det_ne_zero det)
  calc
    s.rank = Fintype.card I := by simpa [I] using hs.count
    _ = Module.finrank (ZMod p) (s.pivotSpan p n) := (finrank_span_eq_card independent).symm

/-- The pivot count is a lower bound for the dimension of any column span
containing the input columns. -/
theorem PrimeState.SoundAt.rank_le {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S) :
    s.rank ≤ Module.finrank (ZMod p) S :=
  hs.rank_eq_finrank_pivotSpan.trans_le (Submodule.finrank_mono hs.pivotSpan_le)

theorem PrimeState.insertAll_sound {s : PrimeState}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} (hs : s.SoundAt S)
    (columns : Array Dense) (valid : ∀ i : Fin columns.size, Canonical p n columns[i])
    (members : ∀ i : Fin columns.size, decodePrime p n columns[i] ∈ S) :
    (s.insertAll columns).SoundAt S := by
  unfold PrimeState.insertAll
  apply Array.foldl_induction (fun _ state => PrimeState.SoundAt state S) hs
  intro i _ h
  exact PrimeState.insert_sound h _ (valid i) (members i)

/-- The runtime fold bounds actual matrix rank for every canonical input table. -/
theorem primeRank_le (columns : Array Dense) (hp : p < 2^32)
    (valid : ∀ i : Fin columns.size, Canonical p n columns[i]) :
    ((PrimeState.empty n p).insertAll columns).rank ≤
      (Matrix.of fun (j : Fin n) (i : Fin columns.size) => decodePrime p n columns[i] j).rank := by
  let A : Matrix (Fin n) (Fin columns.size) (ZMod p) :=
    Matrix.of fun j i => decodePrime p n columns[i] j
  let S := Submodule.span (ZMod p) (Set.range A.col)
  have sound := PrimeState.insertAll_sound (PrimeState.empty_soundAt S hp) columns valid
    (fun i => Submodule.subset_span ⟨i, rfl⟩)
  rw [Matrix.rank_eq_finrank_span_cols]
  exact sound.rank_le

end PivotTable

end
end BDD.NumericalReplay
