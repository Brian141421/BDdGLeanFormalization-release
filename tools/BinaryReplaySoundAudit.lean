import BDdGLeanFormalization.Rank.NumericalReplay.BinaryWedgeSound
import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryDirectRegistry
import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryOrdinary
import BDdGLeanFormalization.GeneralDegree.ArchivedMatrices.BinaryMixed

open BDD.NumericalReplay

#check toggleMask_contains
#check wedge_available_axis
#check assembleWords_testBit
#check BinaryState.packColumn_entry
#check BinaryState.packColumn_lt_of_layout
#check BinaryState.push_sound
#check packed_elimination_rank_le
#print axioms toggleMask_contains
#print axioms wedge_available_axis
#print axioms assembleWords_testBit
#print axioms BinaryState.packColumn_entry
#print axioms BinaryState.packColumn_lt_of_layout
#print axioms BinaryState.push_sound
#print axioms packed_elimination_rank_le

#check binaryWedge_det
#check pack_radial_det
#check pack_axis_det
#check pack_replacement_det
#print axioms binaryWedge_det
#print axioms pack_radial_det
#print axioms pack_axis_det
#print axioms pack_replacement_det

open BDD.GeneralDegree.ArchivedMatrices
#check checkBinaryRows_layout
#check directRank_sound
#check CheckedSpec.checkDirect_sound
#check checkDirectArchive_sound
#print axioms directArchiveKeys_length
#print axioms checkBinaryRows_layout
#print axioms directRank_sound
#print axioms checkDirectArchive_sound
#check gr5_11_order14_rank_of_checked_direct
#print axioms gr5_11_order14_rank_of_checked_direct
#check binaryGraphRun_rank_le
#check binaryCubicRun_rank_le
#check checkOrdinaryArchive_sound
#print axioms binaryGraphRun_rank_le
#print axioms binaryCubicRun_rank_le
#print axioms checkOrdinaryArchive_sound
#check checkOneBlock_sound
#check checkMonitored_sound
#check checkMixedArchive_sound
#print axioms checkOneBlock_sound
#print axioms checkMonitored_sound
#print axioms checkMixedArchive_sound
