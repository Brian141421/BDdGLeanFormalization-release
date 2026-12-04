import BDdGLeanFormalization.GeneralDegree.MatrixCheckIntegration

open BDD.GeneralDegree.MatrixCheckIntegration

#check classification_of_checked_rectangles
#check projective_chart_of_checked_rectangles
#print axioms checkRank_eq_true_iff
#print axioms original_of_checked_rectangles
#print axioms classification_of_checked_rectangles
#print axioms projective_chart_of_checked_rectangles

def main : IO Unit := do
  let start ← IO.monoMsNow
  unless checkCubicRectangles do
    throw (IO.userError "cubic rectangle rank check failed")
  IO.println s!"Both cubic rectangle checks passed in {(← IO.monoMsNow) - start} ms."

#check extended_of_checked_rectangles_and_direct
#print axioms extended_of_checked_rectangles_and_direct
#check classification_of_checked_rectangles_and_direct
#print axioms classification_of_checked_rectangles_and_direct
#check extended_of_checked_binary_families
#print axioms extended_of_checked_binary_families
#check extended_of_checked_cubic_and_direct
#print axioms extended_of_checked_cubic_and_direct

#check BDD.GeneralDegree.ArchivedMatrices.coneCheck_sound
#print axioms BDD.GeneralDegree.ArchivedMatrices.coneCheck_sound
#check BDD.GeneralDegree.ArchivedMatrices.checkConeArchive_sound
#print axioms BDD.GeneralDegree.ArchivedMatrices.checkConeArchive_sound
#check BDD.GeneralDegree.MatrixCheckIntegration.extended_of_checked_cones_and_cubic_and_direct
#print axioms BDD.GeneralDegree.MatrixCheckIntegration.extended_of_checked_cones_and_cubic_and_direct

#check BDD.GeneralDegree.ArchivedMatrices.seedCheck_sound
#print axioms BDD.GeneralDegree.ArchivedMatrices.seedCheck_sound
#check BDD.GeneralDegree.ArchivedMatrices.checkSeedArchive_sound
#print axioms BDD.GeneralDegree.ArchivedMatrices.checkSeedArchive_sound
#check BDD.GeneralDegree.MatrixCheckIntegration.extended_of_checked_binary_and_rectangles
#print axioms BDD.GeneralDegree.MatrixCheckIntegration.extended_of_checked_binary_and_rectangles
