import BDdGLeanFormalization.GeneralDegree.UnitPilots

open BDD.GeneralDegree BDD.GeneralDegree.UnitTransfer Module exteriorPower

section
variable (K : Type*) [Field K] [CharZero K]

example (i : Fin 3) :
    ((extendedConfiguration K 0 0).addCommonLine.planes i).map (orderCommonLine 0 0).toLinearMap =
      (extendedConfiguration K 1 0).planes i := orderCommonLine_planes 0 0 i
example (i : Fin 3) :
    ((extendedConfiguration K 0 1).addCommonLine.planes i).map (orderCommonLine 0 1).toLinearMap =
      (extendedConfiguration K 1 1).planes i := orderCommonLine_planes 0 1 i
example (i : Fin 3) :
    map 5 (orderCommonLine 0 1).toLinearMap ((extendedConfiguration K 0 1).addCommonLine.relation i) =
      (extendedConfiguration K 1 1).relation i := orderCommonLine_relation 0 1 i
example (i : Fin 3) :
    ((extendedConfiguration K 1 0).planes i).map (extendedDual K 0 1).toLinearMap =
      ((extendedConfiguration K 0 1).planes i).dualAnnihilator := extendedDual_planes K 0 1 i
example (i : Fin 3) :
    ((extendedConfiguration K 0 1).planes i).map (extendedDual K 1 0).toLinearMap =
      ((extendedConfiguration K 1 0).planes i).dualAnnihilator := extendedDual_planes K 1 0 i
example : Nonempty (UnitSplitModel K (ExteriorSquare.Coord K 9) 4 4 .enhanced) :=
  unitSplitModel 4 4 (by decide) (by decide) (ExteriorSquare.finrank_coord K 9) .enhanced
end

section
variable (K : Type*) [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK)

example : fullGenericRank K 5 266 297778669 = 464832502309 := by
  rw [gr6_266_profile hc]
  change min _ (capacity 6 260) = _
  rw [← replayCapacity_eq]
  decide +kernel

example : fullGenericRank K 5 266 297778670 = 464832503058 := by
  rw [gr6_266_profile hc]
  change min _ (capacity 6 260) = _
  rw [← replayCapacity_eq]
  decide +kernel

example : fullGenericRank K 7 268 285418708286 = 593956331943166 := by
  rw [gr8_268_profile hc]
  change min _ (capacity 8 260) = _
  rw [← replayCapacity_eq]
  decide +kernel

example : fullGenericRank K 7 268 285418708287 = 593956331943183 := by
  rw [gr8_268_profile hc]
  change min _ (capacity 8 260) = _
  rw [← replayCapacity_eq]
  decide +kernel
end

section
variable (K : Type*) [Field K] [CharZero K]

example : Nonempty (UnitSplitModel K (ExteriorSquare.Coord K 8) 4 3 .cone) :=
  unitConeSplitModel 4 3 (by decide) (by decide) (ExteriorSquare.finrank_coord K 8)

example : UnitAchieves K (unitState 16 3 0 0 1 .cone true (-957)) := by
  have hc : UnitAchieves K (unitState 16 2 0 0 0 .cone true (-153)) := by
    apply (unitAchieves_iff_ordinary K rfl (by decide +kernel)).mpr
    exact ⟨rfl, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, Nat.zero_le _⟩
  exact InternalStep.sound_unit_cone (step := ⟨0,0,-153⟩)
    (right := removalRight 16 3 0 0 1 0 0 .cone (-804))
    (by decide) (by decide) rfl ⟨1,rfl⟩ (by decide +kernel) hc
end
