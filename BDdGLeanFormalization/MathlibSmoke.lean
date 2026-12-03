module

import Mathlib

example {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Submodule K V) :
    Module.finrank K W ≤ Module.finrank K V :=
  Submodule.finrank_le W
