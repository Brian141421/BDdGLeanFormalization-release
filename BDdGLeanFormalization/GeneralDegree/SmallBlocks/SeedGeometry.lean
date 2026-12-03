module

public import BDdGLeanFormalization.GeneralDegree.SmallBlocks.SeedProbes
public import BDdGLeanFormalization.GeneralDegree.UnitTransfer
import Mathlib.Tactic

/-! # Actual subspaces and relation vectors represented by a signed seed -/

open Module Matrix Set Set.powersetCard exteriorPower

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

/-- A list of adapted frames and complements for three-planes. -/
structure Frames (s c : ℕ) where
  bases : Fin s → Fin (3+c) → Fin (3+c) → ℤ
  unitDet : ∀ i, IsUnit (certificateDet (3+c) (Matrix.of (bases i)))

namespace Frames

variable {s c : ℕ} (F : Frames s c)
variable (K : Type*) [Field K]

def frame (i : Fin s) : Fin 3 → Fin (3+c) → ℤ :=
  fun j => F.bases i (j.castAdd c)

def complement (i : Fin s) : Fin c → Fin (3+c) → ℤ :=
  fun j => F.bases i (Fin.natAdd 3 j)

def data (bases complements : List (List (List ℤ))) (i : Fin s) :
    Fin (3+c) → Fin (3+c) → ℤ :=
  fun j k => Sum.elim
    (fun t : Fin 3 => SeedData.intEntry (bases.getD i.val []) t.val k.val)
    (fun t : Fin c => SeedData.intEntry (complements.getD i.val []) t.val k.val)
    (finSumFinEquiv.symm j)

noncomputable def basis (i : Fin s) : Basis (Fin 3 ⊕ Fin c) K (Fin (3+c) → K) :=
  (frameBasis K (F.bases i) (F.unitDet i)).reindex finSumFinEquiv.symm

theorem basis_left (i : Fin s) (j : Fin 3) :
    F.basis K i (.inl j) = fun k => (F.frame i j k : K) := by
  funext k
  simp [basis,frame,frameBasis_apply]

theorem basis_right (i : Fin s) (j : Fin c) :
    F.basis K i (.inr j) = fun k => (F.complement i j k : K) := by
  funext k
  simp [basis,complement,frameBasis_apply]

noncomputable def plane (i : Fin s) : Submodule K (Fin (3+c) → K) :=
  Submodule.span K (range fun j : Fin 3 => fun k => (F.frame i j k : K))

theorem plane_dim (i : Fin s) : finrank K (F.plane K i) = 3 := by
  have h := (F.basis K i).linearIndependent.comp Sum.inl Sum.inl_injective
  simp_rw [Function.comp_def,basis_left] at h
  rw [plane,finrank_span_eq_card h,Fintype.card_fin]

abbrev TIndex (c : ℕ) := Fin 1 ⊕ (Fin 3 × Fin c)

def tangentIndex : Fin s × TIndex c ≃ Fin (s*(1+3*c)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    finSumFinEquiv)).trans finProdFinEquiv

def tangentFrame (i : Fin s) (x : TIndex c) : Fin 3 → Fin (3+c) → ℤ :=
  Sum.elim (fun _ => F.frame i) (fun yz => Function.update (F.frame i) yz.1 (F.complement i yz.2)) x

noncomputable def tangentColumn (i : Fin s) (x : TIndex c) : ⋀[K]^3 (Fin (3+c) → K) :=
  wedgeAt K (F.tangentFrame i x)

theorem tangent_span (i : Fin s) :
    Submodule.span K (range (F.tangentColumn K i)) = wedgePiece (F.plane K i) 2 := by
  have eq : F.tangentColumn K i =
      adaptedTangentGenerators (F.basis K i) ∘ (Equiv.sumCongr (Equiv.ofUnique (Fin 1) Unit) (Equiv.refl _)) := by
    funext x
    rcases x with x|x
    · simp [tangentColumn,tangentFrame,wedgeAt,adaptedTangentGenerators,Function.comp_def,basis_left]
    ·
      change ιMulti K 3 (fun j k => (Function.update (F.frame i) x.1 (F.complement i x.2) j k : K)) =
        ιMulti K 3 (Function.update (F.basis K i ∘ Sum.inl) x.1 (F.basis K i (.inr x.2)))
      congr 1
      funext j k
      by_cases h : j = x.1
      · subst j
        simp [basis_right]
      · simp [Function.update_of_ne h,Function.comp_apply,basis_left]
  rw [eq, (Equiv.sumCongr (Equiv.ofUnique (Fin 1) Unit) (Equiv.refl _)).surjective.range_comp,
    span_adaptedTangentGenerators,plane,coordinateSpan,← Set.range_comp]
  congr 2
  exact congrArg Set.range (funext (F.basis_left K i))

theorem tangent_span_all :
    Submodule.span K (range fun j : Fin (s*(1+3*c)) =>
        F.tangentColumn K ((tangentIndex (s := s) (c := c)).symm j).1 ((tangentIndex (s := s) (c := c)).symm j).2) =
      ⨆ i, wedgePiece (F.plane K i) 2 := by
  let f (ij : Fin s × TIndex c) := F.tangentColumn K ij.1 ij.2
  change Submodule.span K (range (f ∘ (tangentIndex (s := s) (c := c)).symm)) = _
  rw [(tangentIndex (s := s) (c := c)).symm.surjective.range_comp f]
  simp_rw [← tangent_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨j,rfl⟩)
  · refine iSup_le fun i => Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨(i,j),rfl⟩

theorem radial_mem (i : Fin s) :
    wedgeAt K (F.frame i) ∈ powerPiece (F.plane K i) 3 := by
  rw [powerPiece_eq_range]
  let f (j : Fin 3) : F.plane K i := ⟨fun k => (F.frame i j k : K), Submodule.subset_span ⟨j,rfl⟩⟩
  exact ⟨ιMulti K 3 f,map_apply_ιMulti _ _⟩

theorem cofactor_mem (i : Fin s) (j : Fin 2 → Fin 3) :
    wedgeAt K (F.frame i ∘ j) ∈ powerPiece (F.plane K i) 2 := by
  rw [powerPiece_eq_range]
  let f (a : Fin 2) : F.plane K i :=
    ⟨fun k => (F.frame i (j a) k : K), Submodule.subset_span ⟨j a,rfl⟩⟩
  exact ⟨ιMulti K 2 f,map_apply_ιMulti _ _⟩

theorem cone_mem (i : Fin s) (j : Fin c) :
    wedgeAt K (Fin.lastCases (F.complement i j) (F.frame i)) ∈ wedgePiece (F.plane K i) 3 := by
  let f : Fin 4 → Fin (3+c) → K :=
    Fin.lastCases (fun _ => 0) (fun a k => (F.frame i a k : K))
  let w : Fin (3+c) → K := fun k => (F.complement i j k : K)
  have hmem : ιMulti K 4 (Function.update f (Fin.last 3) w) ∈ wedgePiece (F.plane K i) 3 := by
    have hspan : Submodule.span K (range f) = F.plane K i := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨a,rfl⟩
        refine Fin.lastCases ?_ (fun b => ?_) a
        · change f (Fin.last 3) ∈ F.plane K i
          rw [show f (Fin.last 3) = 0 from Fin.lastCases_last ..]
          exact (F.plane K i).zero_mem
        · simpa [f,plane] using (Submodule.subset_span (R := K)
            (s := range (fun j : Fin 3 => fun k => (F.frame i j k : K))) (mem_range_self b))
      · rw [plane]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨b,rfl⟩
        exact Submodule.subset_span ⟨b.castSucc,by simp [f]⟩
    rw [← hspan,wedgePiece_eq_span_replacements f]
    exact Submodule.subset_span ⟨(Fin.last 3,w),rfl⟩
  convert hmem using 3
  rw [wedgeAt]
  congr 1
  funext a k
  refine Fin.lastCases ?_ (fun b => ?_) a
  · change ((Fin.lastCases (motive := fun _ => Fin (3+c) → ℤ) (F.complement i j) (F.frame i) (Fin.last 3)) k : K) =
        Function.update f (Fin.last 3) w (Fin.last 3) k
    rw [Function.update_self,Fin.lastCases_last]
  · rw [Function.update_of_ne (Fin.castSucc_ne_last b)]
    simp only [f,Fin.lastCases_castSucc]

/-- Form the actual relation components using the signed coefficients. -/
noncomputable def relation {l : ℕ} (A : Matrix (Fin (s*(1+3*c))) (Fin l) ℤ) (j : Fin l) (i : Fin s) :
    ⋀[K]^3 (Fin (3+c) → K) :=
  ∑ x : TIndex c, (A ((tangentIndex (s := s) (c := c)) (i,x)) j : K) • F.tangentColumn K i x

theorem relation_mem {l : ℕ} (A : Matrix (Fin (s*(1+3*c))) (Fin l) ℤ) (j : Fin l) (i : Fin s) :
    F.relation K A j i ∈ wedgePiece (F.plane K i) 2 := by
  rw [← F.tangent_span]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self x))

end Frames

end
end BDD.GeneralDegree.SmallBlocks
