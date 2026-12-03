module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SeedData
public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.GraphLayers
import Mathlib.Tactic

/-! # Singular images of the entire FIVE and TWO seed tuples -/

open Module Matrix Set exteriorPower
open ThreePlane

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

def fiveMixA : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0,1,0; -1,1,1; 0,-1,1]
def fiveMixB : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1,-1,0; 1,0,-1; 0,1,0]
def twoMixP : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0,-1,0; 0,0,-1; 1,0,0]

theorem fiveMixA_det : fiveMixA.det = 1 := by
  rw [← certificateDet_eq]
  decide +kernel
theorem fiveMixB_det : fiveMixB.det = 1 := by
  rw [← certificateDet_eq]
  decide +kernel
theorem twoMixP_det : twoMixP.det = 1 := by
  rw [← certificateDet_eq]
  decide +kernel

variable (K : Type*) [Field K]

noncomputable def matrixEquiv (A : Matrix (Fin 3) (Fin 3) ℤ) (h : A.det = 1) :
    Triple K ≃ₗ[K] Triple K := (A.map (Int.castRingHom K)).toLinearEquiv (Pi.basisFun K (Fin 3))
      (by change IsUnit ((Int.castRingHom K).mapMatrix A).det; rw [← RingHom.map_det,h,map_one]; exact isUnit_one)

theorem matrixEquiv_apply (A : Matrix (Fin 3) (Fin 3) ℤ) (h : A.det = 1)
    (x : Triple K) (i : Fin 3) :
    matrixEquiv K A h x i = ∑ j, (A i j : K)*x j := by
  rfl

noncomputable def fiveA := matrixEquiv K fiveMixA fiveMixA_det
noncomputable def fiveB := matrixEquiv K fiveMixB fiveMixB_det
noncomputable def twoP := matrixEquiv K twoMixP twoMixP_det

theorem five_graph_identity (x : Triple K) :
    graphMap blockThree 0 (fiveA K x) + graphMap blockThree 1 (fiveB K x) =
      graphMap blockThree 2 x := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [fiveA,fiveB,matrixEquiv_apply,fiveMixA,fiveMixB,
      graphMap,blockThree,Fin.sum_univ_three]; ring
  · funext i
    fin_cases i <;> simp [fiveA,fiveB,matrixEquiv_apply,fiveMixA,fiveMixB,
      graphMap,Fin.sum_univ_three]; ring

theorem two_graph_identity (x : Triple K) :
    graphMap (blockFour K) (.inl 0) (twoP K x) + graphMap (blockFour K) (.inl 1) x +
      graphMap (blockFour K) (.inr 0) (-(twoP K x)) =
      graphMap (blockFour K) (.inr 1) x := by
  apply Prod.ext
  · funext i
    rcases i with i|i <;> fin_cases i <;>
      simp [twoP,matrixEquiv_apply,twoMixP,graphMap,blockFour,sumArray,blockTwo,Fin.sum_univ_three]
  · funext i
    simp [graphMap]

def projectionTriple {n : ℕ} (f : Fin 3 → Fin n) : (Fin n → K) →ₗ[K] Triple K :=
  LinearMap.pi fun i => LinearMap.proj (f i)

noncomputable def fiveGraphMap : (Fin 7 → K) →ₗ[K] Space K (Fin 3) :=
  ((graphMap blockThree 0).comp (fiveA K).toLinearMap).comp
    (projectionTriple K (fun i => i.castLE (by decide))) +
  ((graphMap blockThree 1).comp (fiveB K).toLinearMap).comp
    (projectionTriple K (fun i => (Fin.natAdd 3 i).castLE (by decide)))

noncomputable def twoGraphMap : (Fin 9 → K) →ₗ[K] Space K (Fin 2 ⊕ Fin 2) :=
  ((graphMap (blockFour K) (.inl 0)).comp (twoP K).toLinearMap).comp
    (projectionTriple K (fun i => i.castLE (by decide))) +
  (graphMap (blockFour K) (.inl 1)).comp
    (projectionTriple K (fun i => (Fin.natAdd 3 i).castLE (by decide))) +
  ((graphMap (blockFour K) (.inr 0)).comp (-(twoP K).toLinearMap)).comp
    (projectionTriple K (fun i => Fin.natAdd 6 i))

/-- The linear parametrization whose columns are the given integral frame. -/
def frameMap {n : ℕ} (f : List (List ℤ)) : Triple K →ₗ[K] (Fin n → K) :=
  (Matrix.of (fun k (j : Fin 3) => (SeedData.intEntry f j.val k.val : K)) :
    Matrix (Fin n) (Fin 3) K).mulVecLin

theorem frameMap_range {n : ℕ} (f : List (List ℤ)) :
    (frameMap K (n := n) f).range =
      Submodule.span K (range fun j : Fin 3 => fun k : Fin n => (SeedData.intEntry f j.val k.val : K)) := by
  rw [frameMap, Matrix.range_mulVecLin]
  rfl

private theorem projection_frameMap {n : ℕ} (f : List (List ℤ)) (indices : Fin 3 → Fin n)
    (enabled : Bool)
    (entries : ∀ a b, SeedData.intEntry f a.val (indices b).val =
      if enabled = true ∧ a = b then 1 else 0) :
    (projectionTriple K indices).comp (frameMap K f) =
      if enabled then LinearMap.id else 0 := by
  have ev (x : Triple K) (i : Fin 3) :
      ((projectionTriple K indices).comp (frameMap K f)) x i =
        ∑ j : Fin 3, ((SeedData.intEntry f j.val (indices i).val : ℤ) : K)*x j := rfl
  apply LinearMap.ext
  intro x
  funext i
  rw [ev]
  cases enabled
  · simp [entries]
  · simp [entries,apply_ite (Int.cast : ℤ → K)]

def fivePlane (K : Type*) [Field K] (i : Fin 3) : Submodule K (Fin 7 → K) :=
  (frameMap K (SeedData.Five.frames.getD i.val [])).range

def twoPlane (K : Type*) [Field K] (i : Fin 4) : Submodule K (Fin 9 → K) :=
  (frameMap K (SeedData.Two.frames.getD i.val [])).range

def fiveE (i : Fin 3) : Fin 7 := i.castLE (by decide)
def fiveF (i : Fin 3) : Fin 7 := (Fin.natAdd 3 i).castLE (by decide)
def twoE (i : Fin 3) : Fin 9 := i.castLE (by decide)
def twoF (i : Fin 3) : Fin 9 := (Fin.natAdd 3 i).castLE (by decide)
def twoG (i : Fin 3) : Fin 9 := Fin.natAdd 6 i

private theorem five_E_entries : ∀ (i a b : Fin 3),
    SeedData.intEntry (SeedData.Five.frames.getD i.val []) a.val (fiveE b).val =
      if (i ≠ 1 ∧ a = b) then 1 else 0 := by decide +kernel
private theorem five_F_entries : ∀ (i a b : Fin 3),
    SeedData.intEntry (SeedData.Five.frames.getD i.val []) a.val (fiveF b).val =
      if (i ≠ 0 ∧ a = b) then 1 else 0 := by decide +kernel
private theorem two_E_entries : ∀ (i : Fin 4) (a b : Fin 3),
    SeedData.intEntry (SeedData.Two.frames.getD i.val []) a.val (twoE b).val =
      if ((i = 0 ∨ i = 3) ∧ a = b) then 1 else 0 := by decide +kernel
private theorem two_F_entries : ∀ (i : Fin 4) (a b : Fin 3),
    SeedData.intEntry (SeedData.Two.frames.getD i.val []) a.val (twoF b).val =
      if ((i = 1 ∨ i = 3) ∧ a = b) then 1 else 0 := by decide +kernel
private theorem two_G_entries : ∀ (i : Fin 4) (a b : Fin 3),
    SeedData.intEntry (SeedData.Two.frames.getD i.val []) a.val (twoG b).val =
      if ((i = 2 ∨ i = 3) ∧ a = b) then 1 else 0 := by decide +kernel

theorem five_graph_planes (i : Fin 3) :
    (fivePlane K i).map (fiveGraphMap K) = (graphMap blockThree i).range := by
  let f := frameMap K (n := 7) (SeedData.Five.frames.getD i.val [])
  have e := projection_frameMap K (SeedData.Five.frames.getD i.val []) fiveE
    (decide (i ≠ 1)) (by simpa only [decide_eq_true_eq] using five_E_entries i)
  have g := projection_frameMap K (SeedData.Five.frames.getD i.val []) fiveF
    (decide (i ≠ 0)) (by simpa only [decide_eq_true_eq] using five_F_entries i)
  change (projectionTriple K fiveE).comp f = if decide (i ≠ 1) then LinearMap.id else 0 at e
  change (projectionTriple K fiveF).comp f = if decide (i ≠ 0) then LinearMap.id else 0 at g
  change f.range.map _ = _
  rw [← LinearMap.range_comp]
  change ((((graphMap blockThree 0).comp (fiveA K).toLinearMap).comp
    (projectionTriple K fiveE) + ((graphMap blockThree 1).comp (fiveB K).toLinearMap).comp
      (projectionTriple K fiveF)).comp f).range = _
  simp only [LinearMap.add_comp,LinearMap.comp_assoc,e,g]
  fin_cases i
  · simp [LinearMap.range_comp,LinearEquiv.range]
  · simp [LinearMap.range_comp,LinearEquiv.range]
  · have eq : ((graphMap blockThree (K := K) 0).comp (fiveA K).toLinearMap +
        (graphMap blockThree 1).comp (fiveB K).toLinearMap) = graphMap blockThree 2 := by
      apply LinearMap.ext
      intro x
      exact five_graph_identity K x
    simp [eq]

def twoIndex : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm

private theorem twoIndex_zero : twoIndex 0 = .inl 0 := by decide +kernel
private theorem twoIndex_one : twoIndex 1 = .inl 1 := by decide +kernel
private theorem twoIndex_two : twoIndex 2 = .inr 0 := by decide +kernel
private theorem twoIndex_three : twoIndex 3 = .inr 1 := by decide +kernel

theorem two_graph_planes (i : Fin 4) :
    (twoPlane K i).map (twoGraphMap K) = (graphMap (blockFour K) (twoIndex i)).range := by
  let f := frameMap K (n := 9) (SeedData.Two.frames.getD i.val [])
  have e := projection_frameMap K (SeedData.Two.frames.getD i.val []) twoE
    (decide (i = 0 ∨ i = 3)) (by simpa only [decide_eq_true_eq] using two_E_entries i)
  have g := projection_frameMap K (SeedData.Two.frames.getD i.val []) twoF
    (decide (i = 1 ∨ i = 3)) (by simpa only [decide_eq_true_eq] using two_F_entries i)
  have h := projection_frameMap K (SeedData.Two.frames.getD i.val []) twoG
    (decide (i = 2 ∨ i = 3)) (by simpa only [decide_eq_true_eq] using two_G_entries i)
  change (projectionTriple K twoE).comp f = if decide (i = 0 ∨ i = 3) then LinearMap.id else 0 at e
  change (projectionTriple K twoF).comp f = if decide (i = 1 ∨ i = 3) then LinearMap.id else 0 at g
  change (projectionTriple K twoG).comp f = if decide (i = 2 ∨ i = 3) then LinearMap.id else 0 at h
  change f.range.map _ = _
  rw [← LinearMap.range_comp]
  change ((((graphMap (blockFour K) (.inl 0)).comp (twoP K).toLinearMap).comp
    (projectionTriple K twoE) + (graphMap (blockFour K) (.inl 1)).comp (projectionTriple K twoF) +
    ((graphMap (blockFour K) (.inr 0)).comp (-(twoP K).toLinearMap)).comp
      (projectionTriple K twoG)).comp f).range = _
  simp only [LinearMap.add_comp,LinearMap.comp_assoc,e,g,h]
  fin_cases i
  · simp [twoIndex_zero,LinearMap.range_comp,LinearEquiv.range,Fin.isValue]
  · simp [twoIndex_one,Fin.isValue]
  · simp [twoIndex_two,LinearMap.range_comp,LinearEquiv.range,Fin.isValue]
  · have eq : ((graphMap (blockFour K) (.inl 0)).comp (twoP K).toLinearMap +
        graphMap (blockFour K) (.inl 1) +
        (graphMap (blockFour K) (.inr 0)).comp (-(twoP K).toLinearMap)) =
        graphMap (blockFour K) (.inr 1) := by
      apply LinearMap.ext
      intro x
      exact two_graph_identity K x
    rw [LinearMap.comp_neg] at eq
    simp [twoIndex_three,eq,Fin.isValue]

/-- Embed a graph space by extending its old coordinates by zero. -/
noncomputable def graphEmbed {I J : Type*} (e : I ↪ J) : Space K I →ₗ[K] Space K J :=
  (LinearMap.pi fun j =>
    @dite ((I → K) →ₗ[K] K) (∃ i, e i = j) (Classical.propDecidable _)
      (fun h => LinearMap.proj (Classical.choose h)) (fun _ => 0)).prodMap
        (LinearMap.id : Triple K →ₗ[K] Triple K)

theorem graphEmbed_comp {I J : Type*} (e : I ↪ J)
    (U : I → I → Triple K) (V : J → J → Triple K) (i : I)
    (hin : ∀ j, V (e j) (e i) = U j i)
    (hout : ∀ j, (¬ ∃ k, e k = j) → V j (e i) = 0) :
    (graphEmbed K e).comp (graphMap U i) = graphMap V (e i) := by
  classical
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · funext j
    simp only [graphEmbed,LinearMap.comp_apply,LinearMap.prodMap_apply,LinearMap.pi_apply]
    split
    · rename_i hj
      change (∑ t, U (Classical.choose hj) i t*x t) = ∑ t, V j (e i) t*x t
      have he : V j (e i) = U (Classical.choose hj) i :=
        (congrArg (fun k => V k (e i)) (Classical.choose_spec hj)).symm.trans (hin _)
      rw [he]
    · rename_i hj
      change 0 = ∑ t, V j (e i) t*x t
      simp [hout j hj]
  · rfl

def fiveLabel {u v z : ℕ} (a : Fin u) : Fin 3 ↪ LayerIndex u v z :=
  ⟨fun i => .inl (.inl (a,i)), by intro i j h; exact (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2⟩

def twoLabel {u v z : ℕ} (a : Fin v) : (Fin 2 ⊕ Fin 2) ↪ LayerIndex u v z :=
  ⟨fun i => .inl (.inr (a,i)), by intro i j h; exact (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).2⟩

theorem five_layer_planes {u v z : ℕ} (U : Fin z → Fin z → Triple K) (a : Fin u) (i : Fin 3) :
    (fivePlane K i).map ((graphEmbed K (fiveLabel (v := v) (z := z) a)).comp (fiveGraphMap K)) =
      (graphMap (layerArray U) (fiveLabel a i)).range := by
  rw [Submodule.map_comp,five_graph_planes,← LinearMap.range_comp]
  congr 1
  apply graphEmbed_comp
  · intro j
    simp [layerArray,sumArray,repeatArray,fiveLabel]
  · intro j hj
    rcases j with (⟨b,t⟩|⟨b,t⟩)|j
    · have hn : b ≠ a := by
        intro he
        subst b
        exact hj ⟨t,rfl⟩
      simp [layerArray,sumArray,repeatArray,fiveLabel,hn]
    · rfl
    · rfl

theorem two_layer_planes {u v z : ℕ} (U : Fin z → Fin z → Triple K) (a : Fin v) (i : Fin 4) :
    (twoPlane K i).map ((graphEmbed K (twoLabel (u := u) (z := z) a)).comp (twoGraphMap K)) =
      (graphMap (layerArray U) (twoLabel a (twoIndex i))).range := by
  rw [Submodule.map_comp,two_graph_planes,← LinearMap.range_comp]
  congr 1
  apply graphEmbed_comp
  · intro j
    simp [layerArray,sumArray,repeatArray,twoLabel]
  · intro j hj
    rcases j with (⟨b,t⟩|⟨b,t⟩)|j
    · rfl
    · have hn : b ≠ a := by
        intro he
        subst b
        exact hj ⟨t,rfl⟩
      simp [layerArray,sumArray,repeatArray,twoLabel,hn]
    · rfl

end
end BDD.GeneralDegree.SmallBlocks
