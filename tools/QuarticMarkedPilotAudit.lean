import BDdGLeanFormalization.GeneralDegree.CubicAlternative.QuarticMarkedPilot

open BDD.GeneralDegree BDD.GeneralDegree.CubicAlternative

#check finrank_sup_iSup_shrink
#check quartic_shrink_cone_slots
#check quartic_marked_prefix
#check quartic_product_prefix_of_achieves
#check quartic_marked_nonradial
#check quartic_marked_signed_single
#check quartic_marked_nonradial_5_46_10169
#check placed_reverseTangent_quartic_annihilator
#check reverseTangent_quartic_replay_model
#check complementaryFourQuartic_model
#check quartic_marked_signed_from_model
#check historical_quartic_root_5_50_13859
#check dual_quartic_right_tangent_family
#check quartic_marked_signed_5_46_10169
#check historical_quartic_root_5_46_10169
#check enhancement_stable_of_support
#check direct_quartic_marked_rank
#check forwardEnhanced_quartic_model
#check quartic_direct_signed_single
#check historical_quartic_root_5_41_6654
#check historical_quartic_root_5_42_7270
#check historical_quartic_root_5_43_7927
#check historical_quartic_root_5_43_7928
#check historical_quartic_profile_5_43
#check historical_quartic_root_5_45_9375
#check historical_quartic_root_5_49_12856
#check historical_quartic_root_5_51_14921
#check historical_quartic_root_5_47_11012
#check historical_quartic_root_5_52_16043
#check historical_quartic_root_5_54_18474
#check historical_quartic_root_5_57_22626
#check finite_achieves_with_quartic_pilot

#print axioms finrank_sup_iSup_shrink
#print axioms quartic_shrink_cone_slots
#print axioms quartic_marked_prefix
#print axioms quartic_product_prefix_of_achieves
#print axioms quartic_marked_nonradial
#print axioms quartic_marked_signed_single
#print axioms quartic_marked_nonradial_5_46_10169
#print axioms placed_reverseTangent_quartic_annihilator
#print axioms reverseTangent_quartic_replay_model
#print axioms complementaryFourQuartic_model
#print axioms quartic_marked_signed_from_model
#print axioms historical_quartic_root_5_50_13859
#print axioms dual_quartic_right_tangent_family
#print axioms quartic_marked_signed_5_46_10169
#print axioms historical_quartic_root_5_46_10169
#print axioms enhancement_stable_of_support
#print axioms direct_quartic_marked_rank
#print axioms forwardEnhanced_quartic_model
#print axioms quartic_direct_signed_single
#print axioms historical_quartic_root_5_41_6654
#print axioms historical_quartic_root_5_42_7270
#print axioms historical_quartic_root_5_43_7927
#print axioms historical_quartic_root_5_43_7928
#print axioms historical_quartic_profile_5_43
#print axioms historical_quartic_root_5_45_9375
#print axioms historical_quartic_root_5_49_12856
#print axioms historical_quartic_root_5_51_14921
#print axioms historical_quartic_root_5_47_11012
#print axioms historical_quartic_root_5_52_16043
#print axioms historical_quartic_root_5_54_18474
#print axioms historical_quartic_root_5_57_22626
#print axioms finite_achieves_with_quartic_pilot

private def r0 : MixedState := ⟨46, 4, 994, 9172, [⟨.multi 3, 1⟩], .tangent, true, -7⟩

example : (⟨0,3609,1⟩ : InternalStep).checkCore r0 = none := by decide +kernel

example : (⟨0,3608,0⟩ : InternalStep).checkCore r0 = none := by decide +kernel

#check gr57_radial_cubic
#print axioms gr57_radial_cubic
#check gr57_tangent_cubic
#print axioms gr57_tangent_cubic
#check gr57_right_radial
#print axioms gr57_right_radial
#check gr57_right_tangent
#print axioms gr57_right_tangent
#check historical_root_4_53_1855
#print axioms historical_root_4_53_1855
#check classification_of_checked_final_archive
#print axioms classification_of_checked_final_archive
#check secant_cone_of_checked_final_archive
#print axioms secant_cone_of_checked_final_archive
#check projective_chart_of_checked_final_archive
#print axioms projective_chart_of_checked_final_archive

#check classification_of_checked_final_replay
#print axioms classification_of_checked_final_replay
#check secant_cone_of_checked_final_replay
#print axioms secant_cone_of_checked_final_replay
#check projective_chart_of_checked_final_replay
#print axioms projective_chart_of_checked_final_replay
