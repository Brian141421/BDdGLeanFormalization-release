module

public import BDdGLeanFormalization.ExteriorMultiplication
public import BDdGLeanFormalization.JointInjectivity
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Downward independence in exterior powers
-/

public section

open Module

namespace exteriorPower

variable {R V I : Type*} [CommRing R] [Nontrivial R] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]

/-- If right wedging degree-`d` submodules into degree `d + e` places them inside
corresponding independent submodules, then the original submodules are independent. -/
theorem iSupIndep_of_wedge {d e : ℕ} (hde : d + e ≤ finrank R V)
    {C : I → Submodule R (⋀[R]^d V)} {S : I → Submodule R (⋀[R]^(d + e) V)}
    (hS : iSupIndep S) (hmap : ∀ i, ∀ x ∈ C i, ∀ y, wedge R V d e x y ∈ S i) :
    iSupIndep C := by
  let L := (wedge R V d e).flip
  refine iSupIndep.of_iInf_ker_eq_bot L (fun _ => hS) (fun y i => ?_) ?_
  · exact Submodule.map_le_iff_le_comap.mpr fun x hx => hmap i x hx y
  · apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    exact eq_zero_of_forall_wedge_eq_zero hde x fun y =>
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx y)

/-- A degree-indexed family closed under right exterior multiplication is independent
in each degree below an independent degree in the stable range. -/
theorem iSupIndep_of_wedge_closed
    (C : (d : ℕ) → I → Submodule R (⋀[R]^d V))
    {d q : ℕ} (hdq : d ≤ q) (hq : q ≤ finrank R V) (hC : iSupIndep (C q))
    (hmap : ∀ a b i, ∀ x ∈ C a i, ∀ y, wedge R V a b x y ∈ C (a + b) i) :
    iSupIndep (C d) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hdq
  exact iSupIndep_of_wedge hq hC (hmap d e)

/-- Independence of the degree-`q` pieces of two-sided exterior ideals descends to degree `d`.
The pieces are intersections with the graded submodules, so the ideals themselves need not
be homogeneous. -/
theorem iSupIndep_ideal_degree (P : I → Ideal (ExteriorAlgebra R V))
    [∀ i, (P i).IsTwoSided] {d q : ℕ} (hdq : d ≤ q) (hq : q ≤ finrank R V)
    (hP : iSupIndep (fun i => ((P i).restrictScalars R).comap (⋀[R]^q V).subtype)) :
    iSupIndep (fun i => ((P i).restrictScalars R).comap (⋀[R]^d V).subtype) := by
  refine iSupIndep_of_wedge_closed
    (fun a i => ((P i).restrictScalars R).comap (⋀[R]^a V).subtype) hdq hq hP ?_
  intro a b i x hx y
  change ((wedge R V a b x y : ⋀[R]^(a + b) V) : ExteriorAlgebra R V) ∈ P i
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul]
  exact (P i).mul_mem_right (y : ExteriorAlgebra R V) hx

end exteriorPower
