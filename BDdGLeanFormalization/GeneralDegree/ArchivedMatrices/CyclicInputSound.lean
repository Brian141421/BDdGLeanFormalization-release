module

public import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicGeometry
public import BDdGLeanFormalization.Rank.NumericalReplay.CyclicInput
public import BDdGLeanFormalization.Rank.NumericalReplay.PrimeSound
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Init.Data.Int.Bitwise.Lemmas

/-! # The executable orbit check validates the normalized diagonal action -/

namespace BDD.GeneralDegree.ArchivedMatrices

@[expose] public section

open BDD.NumericalReplay RankCertificate Set Module

private theorem rangeAll {n : Nat} {f : Nat → Bool}
    (checked : (Array.range n).all f = true) (i : Nat) (hi : i < n) :
    f i = true := by
  rw [← Array.all_toList, List.all_eq_true] at checked
  exact checked i (by simpa only [Array.toList_range, List.mem_range] using hi)

private theorem powModAux_lt (p fuel e a acc : Nat) (ha : acc < p) :
    powModAux p fuel e a acc < p := by
  induction fuel generalizing e a acc with
  | zero => exact ha
  | succ fuel ih =>
    rw [powModAux]
    apply ih
    split
    · exact ha
    · exact Nat.mod_lt _ (Nat.zero_lt_of_lt ha)

private theorem powMod_lt (p a e : Nat) (hp : 1 < p) : powMod a e p < p :=
  powModAux_lt _ _ _ _ _ hp

/-- The order check for the compiled root is exactly the primitive-root criterion. -/
theorem cyclicRootOK_sound (n p zeta : Nat) [Fact p.Prime] (positive : 0 < n)
    (checked : cyclicRootOK n p zeta = true) :
    IsPrimitiveRoot (zeta : ZMod p) n := by
  simp only [cyclicRootOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨_, period⟩, minimal⟩ := checked
  have powOne : (zeta : ZMod p)^n = 1 := by rw [← powMod_cast, period, Nat.cast_one]
  refine ⟨powOne, fun j eq => ?_⟩
  let r := j%n
  have low : r < n := Nat.mod_lt _ positive
  have reduced : (zeta : ZMod p)^r = 1 :=
    (pow_eq_pow_of_modEq (Nat.mod_modEq j n) powOne).trans eq
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have residue := rangeAll minimal r low
  by_contra nodvd
  have rnz : r ≠ 0 := fun h => nodvd (Nat.dvd_of_mod_eq_zero h)
  have report : powMod zeta r p ≠ 1 := by simpa [rnz] using residue
  apply report
  have h := congrArg ZMod.val reduced
  rw [← powMod_cast, ZMod.val_natCast_of_lt (powMod_lt _ _ _ hp), ZMod.val_one] at h
  exact h

def decodedCyclicWeights {n : Nat} (weights : Array Nat)
    (bounds : ∀ i : Fin n, weights[i.val]! < n) (i : Fin n) : Fin n :=
  ⟨weights[i.val]!, bounds i⟩

def cyclicFrame (p q h : Nat) (frame : Graph) : Frame (ZMod p) (Fin (q+1+h)) q :=
  fun i j => (frame[i.val]!)[j.val]!

/-- The modular character difference is the ratio of the two diagonal scalars. -/
private theorem orbitFactor {K : Type*} [Field K] (ζ : K) {n : Nat}
    (period : ζ^n = 1) (ζne : ζ ≠ 0) (t a b : Fin n) :
    ζ^(t.val * ((b.val+n-a.val)%n)%n) = (ζ^(t.val*a.val))⁻¹ * ζ^(t.val*b.val) := by
  have pa : ζ^(t.val*a.val) ≠ 0 := pow_ne_zero _ ζne
  apply (eq_inv_mul_iff_mul_eq₀ pa).mpr
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ period
  have sub : b.val+n-a.val+a.val = b.val+n := by have := a.isLt; omega
  have diff : (b.val+n-a.val)%n+a.val ≡ b.val [MOD n] := by
    calc
      _ ≡ (b.val+n-a.val)+a.val [MOD n] := (Nat.mod_modEq _ _).add_right _
      _ ≡ b.val [MOD n] := by rw [sub]; simp [Nat.ModEq]
  exact ((Nat.mod_modEq _ _).add_left _).trans (by
    rw [← Nat.mul_add]
    simpa only [Nat.add_comm a.val] using diff.mul_left t.val)

/-- The successful executable comparison identifies every archived frame
of this orbit with its normalized diagonal transform. -/
theorem sameOrbit_sound {p q h : Nat} [Fact p.Prime] (zeta : Nat)
    (frame : Graph) (orbit : Array Graph) (weights : Array Nat)
    (width : weights.size = q+1+h) (rows : frame.size = q+1)
    (bounds : ∀ i : Fin (q+1+h), weights[i.val]! < q+1+h)
    (period : (zeta : ZMod p)^(q+1+h) = 1) (nonzero : (zeta : ZMod p) ≠ 0)
    (checked : sameOrbit frame orbit weights (cyclicPowers (q+1+h) p zeta) p = true)
    (t : Fin (q+1+h)) :
    cyclicFrame p q h orbit[t.val]! =
      diagonalGraph (fun j => (zeta : ZMod p)^(t.val*(decodedCyclicWeights weights bounds j).val))
        (cyclicFrame p q h frame) := by
  unfold sameOrbit at checked
  dsimp only at checked
  rw [width] at checked
  have point := rangeAll (Bool.and_eq_true_iff.mp checked).2 t.val t.isLt
  have body := (Bool.and_eq_true_iff.mp point).2
  rw [rows] at body
  funext i j
  have ith := rangeAll body i.val i.isLt
  have coord := rangeAll (Bool.and_eq_true_iff.mp ith).2 j.val j.isLt
  have eq := beq_iff_eq.mp coord
  change (((orbit[t.val]!)[i.val]!)[j.val]! : ZMod p) = _
  rw [eq, ZMod.natCast_mod, Nat.cast_mul]
  let w := decodedCyclicWeights weights bounds
  let u := t.val * ((weights[j.val]!+(q+1+h)-weights[i.val]!)%(q+1+h))%(q+1+h)
  have read : (cyclicPowers (q+1+h) p zeta)[u]! = powMod zeta u p := by
    have hu : u < q+1+h := Nat.mod_lt _ (by omega)
    rw [getElem!_pos _ u (by simpa [cyclicPowers] using hu)]
    simp [cyclicPowers]
  rw [read, powMod_cast]
  change ((frame[i.val]!)[j.val]! : ZMod p) *
      (zeta : ZMod p)^(t.val*(((w j).val+(q+1+h)-(w (i.castAdd h)).val)%(q+1+h))%(q+1+h)) =
        ((zeta : ZMod p)^(t.val*(w (i.castAdd h)).val))⁻¹ *
          (zeta : ZMod p)^(t.val*(w j).val) * ((frame[i.val]!)[j.val]! : ZMod p)
  rw [orbitFactor _ period nonzero t (w (i.castAdd h)) (w j), mul_comm]

/-- The arithmetic and chart information extracted from the runtime header. -/
theorem cyclicHeader_params (input : CyclicInput) (checked : input.headerOK = true) :
    input.weights.size = input.n ∧
    (∀ i : Fin input.n, input.weights[i.val]! < input.n) ∧
    cyclicRootOK input.n input.p input.zeta = true ∧
    ∀ j : Fin input.seeds.size, (input.seeds[j.val]!).size = input.k := by
  cases input with
  | mk n k p group zeta weights seeds points orbits =>
    simp only [CyclicInput.headerOK, Bool.and_eq_true, beq_iff_eq,
      Array.all_append] at checked
    obtain ⟨⟨⟨_, dimensions, weightsOK⟩, root⟩, _, seedCharts, _⟩ := checked
    refine ⟨dimensions, ?_, root, ?_⟩
    · intro i
      have hi : i.val < weights.size := dimensions.symm ▸ i.isLt
      have h := Array.all_eq_true.mp weightsOK i.val hi
      simpa only [getElem!_pos weights i.val hi, decide_eq_true_eq] using h
    · intro j
      have h := Array.all_eq_true.mp seedCharts j.val j.isLt
      simpa only [getElem!_pos seeds j.val j.isLt] using
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

/-- A successful coordinate comparison binds the actual finite-field graph
matrix to the cyclic input prefix, including the ordinary points. -/
theorem packedPrefixOK_matrix {s : Spec} (input : CyclicInput) (bits : Nat)
    (packed : Array (Array Nat)) (encoding : s.frames = .packed bits packed)
    (degree : input.k = s.predDegree+1) (dimension : input.n = s.predDegree+1+s.height)
    (checked : input.packedPrefixOK s.order bits packed = true) :
    s.matrix.map (Int.castRingHom (ZMod s.prime)) = graphMatrix (fun t : Fin s.order =>
      cyclicFrame s.prime s.predDegree s.height (input.frameAt t.val)) := by
  rw [Spec.matrix, graphMatrix_map]
  congr 1
  funext t i j
  have prefixOK := (Bool.and_eq_true_iff.mp checked).2
  have point := rangeAll prefixOK t.val t.isLt
  have row := rangeAll point i.val (by rw [degree]; exact i.isLt)
  have value := rangeAll row j.val (by rw [dimension]; exact j.isLt)
  change Int.castRingHom (ZMod s.prime) (s.frames.entry t.val i.val j.val) =
    (((input.frameAt t.val)[i.val]!)[j.val]! : ZMod s.prime)
  rw [encoding]
  have castEntry : (Encoding.packed bits packed).entry t.val i.val j.val =
      ((((packed[t.val]!)[i.val]!) >>> (bits*j.val)) % 2^bits : Nat) := by
    simp only [Encoding.entry, Int.natCast_emod, Int.natCast_shiftRight, Nat.cast_pow, Nat.cast_ofNat]
  rw [castEntry, map_natCast, beq_iff_eq.mp value]

/-- The stored orbit frames accepted by the executable generate exactly the
diagonal orbit of the graph columns of the seed frames. -/
theorem checkedCyclicOrbitSpan {p q h : Nat} [Fact p.Prime] (zeta : Nat)
    (seeds : Array Graph) (orbits : Array (Array Graph)) (weights : Array Nat)
    (width : weights.size = q+1+h)
    (bounds : ∀ i : Fin (q+1+h), weights[i.val]! < q+1+h)
    (root : cyclicRootOK (q+1+h) p zeta = true)
    (charts : ∀ j : Fin seeds.size, (seeds[j.val]!).size = q+1)
    (checked : ∀ j : Fin seeds.size,
      sameOrbit seeds[j.val]! orbits[j.val]! weights (cyclicPowers (q+1+h) p zeta) p = true) :
    Submodule.span (ZMod p) (range (fun a : Fin (q+1+h) × (Fin seeds.size × GraphColumn q h) =>
      graphColumnVector (cyclicFrame p q h (orbits[a.2.1.val]!)[a.1.val]!) a.2.2)) =
      cyclicOrbitSpan (graphCharacter (q := q) (decodedCyclicWeights weights bounds) (by omega))
        (zeta : ZMod p) (fun a : Fin seeds.size × GraphColumn q h =>
          graphColumnVector (cyclicFrame p q h seeds[a.1.val]!) a.2) := by
  have primitive := cyclicRootOK_sound (q+1+h) p zeta (by omega) root
  have nonzero : (zeta : ZMod p) ≠ 0 := by
    intro hz
    have period := primitive.pow_eq_one
    rw [hz, zero_pow (by omega : q+1+h ≠ 0)] at period
    exact zero_ne_one period
  have frames (a : Fin (q+1+h) × (Fin seeds.size × GraphColumn q h)) :
      cyclicFrame p q h (orbits[a.2.1.val]!)[a.1.val]! =
        diagonalGraph (fun j => (zeta : ZMod p)^
          (a.1.val*(decodedCyclicWeights weights bounds j).val)) (cyclicFrame p q h seeds[a.2.1.val]!) :=
    sameOrbit_sound zeta _ _ weights width (charts a.2.1) bounds primitive.pow_eq_one
      nonzero (checked a.2.1) a.1
  have eq :
      (fun a : Fin (q+1+h) × (Fin seeds.size × GraphColumn q h) =>
        graphColumnVector (cyclicFrame p q h (orbits[a.2.1.val]!)[a.1.val]!) a.2.2) =
      fun a =>
        graphColumnVector (diagonalGraph (fun j => (zeta : ZMod p)^
          (a.1.val*(decodedCyclicWeights weights bounds j).val))
            (cyclicFrame p q h seeds[a.2.1.val]!)) a.2.2 := by
    funext a
    exact congrArg (fun frame => graphColumnVector frame a.2.2) (frames a)
  rw [eq]
  exact span_diagonalGraph_orbit (q := q) (h := h) (decodedCyclicWeights weights bounds)
    (by omega) (zeta : ZMod p) primitive.pow_eq_one nonzero
    (fun j : Fin seeds.size => cyclicFrame p q h seeds[j.val]!)

theorem graphMatrix_col_eq_vector {K : Type*} [Field K] {q h r : Nat}
    (f : Fin r → Frame K (Fin (q+1+h)) q) (t : Fin r) (c : GraphColumn q h) :
    (graphMatrix f).col (t,c) = graphColumnVector (f t) c := by
  cases c <;> rfl

/-- The non-orbit portion of a selected prefix, in the stored order. -/
def cyclicOrdinarySpan (s : Spec) [Fact s.prime.Prime] (input : CyclicInput) :
    Submodule (ZMod s.prime) (powersetCard (Fin (s.predDegree+1+s.height)) (s.predDegree+1) → ZMod s.prime) :=
  Submodule.span _ (range (fun a : Fin (s.order-input.n*input.seeds.size) × GraphColumn s.predDegree s.height =>
    graphColumnVector (cyclicFrame s.prime s.predDegree s.height input.points[a.1.val]!) a.2))

private theorem frameAt_span (s : Spec) [Fact s.prime.Prime] (input : CyclicInput)
    (dimension : input.n = s.predDegree+1+s.height) (complete : input.n*input.seeds.size ≤ s.order) :
    Submodule.span (ZMod s.prime) (range (graphMatrix (fun t : Fin s.order =>
      cyclicFrame s.prime s.predDegree s.height (input.frameAt t.val))).col) =
    Submodule.span (ZMod s.prime) (range (fun a : Fin (s.predDegree+1+s.height) ×
        (Fin input.seeds.size × GraphColumn s.predDegree s.height) =>
      graphColumnVector (cyclicFrame s.prime s.predDegree s.height (input.orbits[a.2.1.val]!)[a.1.val]!) a.2.2)) ⊔
      cyclicOrdinarySpan s input := by
  let n := s.predDegree+1+s.height
  have hn : 0 < n := by dsimp [n]; omega
  have dim : input.n = n := dimension
  have full : n*input.seeds.size ≤ s.order := dim ▸ complete
  rw [cyclicOrdinarySpan, ← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨t,c⟩,rfl⟩
    rw [graphMatrix_col_eq_vector]
    by_cases orbit : t.val < n*input.seeds.size
    · left
      have seed : t.val/n < input.seeds.size := (Nat.div_lt_iff_lt_mul hn).mpr (by
        rw [Nat.mul_comm]; exact orbit)
      refine ⟨(⟨t.val%n,Nat.mod_lt _ hn⟩,⟨t.val/n,seed⟩,c), ?_⟩
      simp only [CyclicInput.frameAt, dim, ite_eq_left orbit]
    · right
      have point : t.val-n*input.seeds.size < s.order-input.n*input.seeds.size := by
        rw [dim]
        omega
      refine ⟨(⟨t.val-n*input.seeds.size,point⟩,c), ?_⟩
      simp only [CyclicInput.frameAt, dim, ite_eq_right orbit]
  · intro hx
    rcases hx with ⟨⟨t,j,c⟩,rfl⟩ | ⟨⟨t,c⟩,rfl⟩
    · let i := n*j.val+t.val
      have rem : i%n = t.val := by
        dsimp only [i]
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (show t.val < n from t.isLt)]
      have div : i/n = j.val := by
        rw [show i = t.val+n*j.val from Nat.add_comm _ _, Nat.add_mul_div_left _ _ hn,
          Nat.div_eq_of_lt t.isLt, zero_add]
      have low : i < n*input.seeds.size := by
        have jump : n*(j.val+1) ≤ n*input.seeds.size :=
          Nat.mul_le_mul_left n (Nat.succ_le_of_lt j.isLt)
        rw [Nat.mul_add, Nat.mul_one] at jump
        have time_lt : t.val < n := t.isLt
        dsimp [i]
        omega
      refine ⟨(⟨i,low.trans_le full⟩,c), ?_⟩
      rw [graphMatrix_col_eq_vector]
      simp only [CyclicInput.frameAt, dim, ite_eq_left low, div, rem]
    · let i := n*input.seeds.size+t.val
      have top : i < s.order := by
        have bound (a : Nat) : a < s.order-input.n*input.seeds.size →
            a < s.order-n*input.seeds.size := by rw [dim]; exact id
        have ht := bound t.val t.isLt
        dsimp [i]
        omega
      have low : ¬ i < n*input.seeds.size := by dsimp [i]; omega
      have subtract : i-n*input.seeds.size = t.val := by dsimp [i]; omega
      refine ⟨(⟨i,top⟩,c), ?_⟩
      rw [graphMatrix_col_eq_vector]
      simp only [CyclicInput.frameAt, dim, ite_eq_right low, subtract]

/-- The packed registry matrix splits into the diagonal orbit span and the
ordinary prefix. This accounts for every column in the selected order. -/
theorem packedCyclic_span (s : Spec) [Fact s.prime.Prime] (input : CyclicInput) (bits : Nat)
    (packed : Array (Array Nat)) (encoding : s.frames = .packed bits packed)
    (degree : input.k = s.predDegree+1) (dimension : input.n = s.predDegree+1+s.height)
    (complete : input.n*input.seeds.size ≤ s.order)
    (packedOK : input.packedPrefixOK s.order bits packed = true)
    (width : input.weights.size = s.predDegree+1+s.height)
    (bounds : ∀ i : Fin (s.predDegree+1+s.height), input.weights[i.val]! < s.predDegree+1+s.height)
    (root : cyclicRootOK (s.predDegree+1+s.height) s.prime input.zeta = true)
    (charts : ∀ j : Fin input.seeds.size, (input.seeds[j.val]!).size = s.predDegree+1)
    (checked : ∀ j : Fin input.seeds.size,
      sameOrbit input.seeds[j.val]! input.orbits[j.val]! input.weights
        (cyclicPowers (s.predDegree+1+s.height) s.prime input.zeta) s.prime = true) :
    Submodule.span (ZMod s.prime) (range (s.matrix.map (Int.castRingHom (ZMod s.prime))).col) =
    cyclicOrbitSpan (graphCharacter (q := s.predDegree) (decodedCyclicWeights input.weights bounds) (by omega))
      (input.zeta : ZMod s.prime) (fun a : Fin input.seeds.size × GraphColumn s.predDegree s.height =>
        graphColumnVector (cyclicFrame s.prime s.predDegree s.height input.seeds[a.1.val]!) a.2) ⊔
      cyclicOrdinarySpan s input := by
  rw [packedPrefixOK_matrix input bits packed encoding degree dimension packedOK,
    frameAt_span s input dimension complete,
    checkedCyclicOrbitSpan input.zeta input.seeds input.orbits input.weights width bounds root charts checked]

end
end BDD.GeneralDegree.ArchivedMatrices
