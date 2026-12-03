module

public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Submodule independence and joint injectivity
-/

public section

variable {R A I J : Type*} {E : J → Type*}
  [Ring R] [AddCommGroup A] [Module R A]
  [∀ j, AddCommGroup (E j)] [∀ j, Module R (E j)]

/-- A family of submodules is independent if a jointly injective family of linear maps sends
each submodule into the corresponding member of an independent family in each target. -/
theorem iSupIndep.of_iInf_ker_eq_bot {C : I → Submodule R A}
    {S : (j : J) → I → Submodule R (E j)} (L : (j : J) → A →ₗ[R] E j)
    (hS : ∀ j, iSupIndep (S j)) (hmap : ∀ j i, (C i).map (L j) ≤ S j i)
    (hker : (⨅ j, LinearMap.ker (L j)) = ⊥) : iSupIndep C := by
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero C).2 ?_
  intro s v hv hsum i hi
  have hzero (j : J) : L j (v i) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (S j)).1 (hS j) s (fun k => L j (v k))
      (fun k hk => hmap j k (Submodule.mem_map_of_mem (hv k hk)))
      (by rw [← map_sum, hsum, map_zero]) i hi
  have hmem : v i ∈ ⨅ j, LinearMap.ker (L j) :=
    (Submodule.mem_iInf _).mpr fun j => LinearMap.mem_ker.mpr (hzero j)
  simpa [hker] using hmem
