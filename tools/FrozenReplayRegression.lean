import BDdGLeanFormalization.GeneralDegree.FiniteReplay

open BDD.GeneralDegree BDD.GeneralDegree.CubicAlternative

example : (⟨4,332,392499⟩ : RootKey) ∈ finishingKeys := by decide +kernel

#check cubic_prefix_replacing_proxy_family
#print axioms cubic_prefix_replacing_proxy_family
#check cubic_extend_supported_family
#print axioms cubic_extend_supported_family
#check forward_frozen_prefix_of_computations
#print axioms forward_frozen_prefix_of_computations
#check separated_tangent_frozen_prefix
#print axioms separated_tangent_frozen_prefix
#check frozen_4_332_392499_root
#print axioms frozen_4_332_392499_root
