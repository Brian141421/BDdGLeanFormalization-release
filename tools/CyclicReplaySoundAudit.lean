import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.CyclicRows

open RankCertificate BDD.GeneralDegree.ArchivedMatrices

#check stable_blocks_of_characterAction
#print axioms stable_blocks_of_characterAction

#check rank_add_cyclicOrbit
#print axioms rank_add_cyclicOrbit

#check graphColumnVector_diagonal
#print axioms graphColumnVector_diagonal

#check cyclicRootOK_sound
#print axioms cyclicRootOK_sound

#check sameOrbit_sound
#print axioms sameOrbit_sound

#check packedPrefixOK_matrix
#print axioms packedPrefixOK_matrix

#check packedCyclic_span
#print axioms packedCyclic_span

#check graphColumnVector_append_replacement
#print axioms graphColumnVector_append_replacement

open BDD.NumericalReplay

#check checkParents_sound
#print axioms checkParents_sound
#check wedgePrefix_sound
#print axioms wedgePrefix_sound
#check checkCyclicRows_layout
#print axioms checkCyclicRows_layout
#check cyclicWedge_radial
#print axioms cyclicWedge_radial
#check signedCofactor_cast
#print axioms signedCofactor_cast
#check cyclicWedge_replacement
#print axioms cyclicWedge_replacement
#print axioms replay_choose_eq
