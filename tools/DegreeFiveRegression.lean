import BDdGLeanFormalization.GeneralDegree.DegreeFive.Uniform

open BDD.GeneralDegree BDD.GeneralDegree.UnitTransfer BDD.GeneralDegree.DegreeFive

set_option maxRecDepth 8192

section
variable (K : Type*) [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK)

private theorem exactRank (hComp : BDD.Computations.ComputeOK) {d r R : ℕ} (hd : 75 ≤ d)
    (h : min (r*tangentSize 5 d) (capacity 5 d) = R) :
    fullGenericRank K 4 (5+d) r = R :=
  (profile_of_computations hComp hd r).trans h

example : fullGenericRank K 4 80 63936 = 24039936 :=
  exactRank K hc (d := 75) (by decide) (by rw [← replayCapacity_eq]; decide +kernel)
example : fullGenericRank K 4 80 63937 = 24040016 :=
  exactRank K hc (d := 75) (by decide) (by rw [← replayCapacity_eq]; decide +kernel)
example : fullGenericRank K 4 96 134044 = 61124064 :=
  exactRank K hc (d := 91) (by decide) (by rw [← replayCapacity_eq]; decide +kernel)
example : fullGenericRank K 4 204 2813604 = 2802349584 :=
  exactRank K hc (d := 199) (by decide) (by rw [← replayCapacity_eq]; decide +kernel)
example : fullGenericRank K 4 204 2813605 = 2802350040 :=
  exactRank K hc (d := 199) (by decide) (by rw [← replayCapacity_eq]; decide +kernel)
example : fullGenericRank K 4 205 2869539 = 2872408539 :=
  exactRank K hc (d := 200) (by decide) (by rw [← replayCapacity_eq]; decide +kernel)
example : fullGenericRank K 4 205 2869540 = 2872408791 :=
  exactRank K hc (d := 200) (by decide) (by rw [← replayCapacity_eq]; decide +kernel)
example : fullGenericRank K 4 206 2926303 = 2943860818 :=
  exactRank K hc (d := 201) (by decide) (by rw [← replayCapacity_eq]; decide +kernel)
example : fullGenericRank K 4 206 2926304 = 2943861746 :=
  exactRank K hc (d := 201) (by decide) (by rw [← replayCapacity_eq]; decide +kernel)

example {d : ℕ} (hd : 75 ≤ d) (r : ℕ) :
    fullGenericRank K 4 (5+d) r = min (r*tangentSize 5 d) (capacity 5 d) :=
  profile_of_computations hc hd r

example (r : ℕ) : fullGenericRank K 4 204 r =
    min (r*tangentSize 5 199) (capacity 5 199) :=
  bridge_profile_of_computations hc (d := 199) (by decide) (by decide) r

example (r : ℕ) : fullGenericRank K 4 205 r =
    min (r*tangentSize 5 200) (capacity 5 200) :=
  ordinary_profile_of_checkpoints K (k := 5) (d := 200) (by decide)
    (tail_achieves_of_computations hc (by decide) (Or.inl rfl))
    (tail_achieves_of_computations hc (by decide) (Or.inr rfl)) r

example : AchievesRoot K ⟨5,75,63936⟩ :=
  RootRecord.sound_degreeFive_supported hc ((List.all_eq_true.mp Bridge.records00_checked) Bridge.root_75_63936 (by simp [Bridge.records00]))

example : Module.finrank K (limitRight K 0) = 12 :=
  (limitExtension_ranks K 0).1

example : ∃ (L : Submodule K (⋀[K]^5 (Fin 8 → K))) (R : Submodule K (⋀[K]^4 (Fin 8 → K))),
    OrbitRelated (p := 5) (H := Fin 8 → K) (V := ExteriorSquare.Coord K 8) L (templateAt K 5 3 .cone) ∧
    OrbitRelated (p := 5) (H := (Fin 8 → K) × K) (V := ExteriorSquare.Coord K 9)
      ((L.prod R).map (exteriorPower.Hyperplane.join 4)) (templateAt K 5 4 .enhanced) ∧
    Module.finrank K R = 4 :=
  enhanced_model (K := K) (H := Fin 8 → K) 0 (by simp)

example (t : K) :
    baseConeMap K t ![1,0,0,0,0,0,0,0] = ((0,0),-1) := by
  rw [baseConeMap_apply]
  ext i <;> first | (fin_cases i <;> rfl) | norm_num

example (t : K) :
    baseConeMap K t ![0,0,0,0,1,0,0,0] = ((0,2*t),2) := by
  rw [baseConeMap_apply]
  ext i <;> first | (fin_cases i <;> rfl) | norm_num

example (t : K) (ht : t ≠ 0) :
    OrbitRelated (p := 5) (H := ConeHyperplane K 0 × K) (V := ExteriorSquare.Coord K 8)
      (⨆ i, exteriorPower.wedgePiece (Submodule.span K (Set.range (coneFrameAt K 0 t i))) 4)
      (templateAt K 5 3 .cone) :=
  coneFamily_nonzero_orbit K 0 t ht

example :
    (⨆ i, exteriorPower.wedgePiece (Submodule.span K (Set.range (coneFrameAt K 0 0 i))) 4) =
      ((⊥ : Submodule K (⋀[K]^5 (ConeHyperplane K 0))).prod (limitRight K 0)).map
        (exteriorPower.Hyperplane.join 4) :=
  coneFamily_zero_product K 0

end

private def badRoot : RootRecord :=
  { Bridge.root_75_63936 with split :=
    { Bridge.root_75_63936.split with blocks := unitBlocks 292 } }

example : badRoot.check badRoot.key [] = false := by decide +kernel
example : ({ Bridge.root_75_63937.split with blocks := [⟨.unit,0⟩] } : RootStep).check
    ⟨5,75,63937⟩ = none := by decide +kernel
example : (InternalStep.mk 56130 2991 0).check (unitState 5 74 59939 3124 291 .enhanced false (-80)) =
    none := by decide +kernel
example : Terminal.check (unitState 75 2 1 926 0 .cone true 0) .square = false := by decide +kernel
example : unitBlocks 0 = [] := rfl

private def checkLeft (s : MixedState) (a b : ℕ) : Option MixedState :=
  ((InternalStep.mk a b 0).check s).map Prod.fst

example : (RootStep.mk false 2799550 69989 (unitBlocks 188) (-252) 0).check ⟨5,200,2869539⟩ =
    some ((unitState 5 199 2799550 69425 188 .enhanced false (-252)), (unitState 200 4 69425 2799550 188 .tangent true (0))) := by decide +kernel
example : checkLeft (unitState 5 199 2799550 69425 188 .enhanced false (-252)) 2731076 67488 = some (unitState 5 198 2731076 135962 188 .cone false (0)) :=
  by decide +kernel
example : checkLeft (unitState 5 198 2731076 135962 188 .cone false (0)) 2663892 133502 = some (unitState 5 197 2663892 200686 0 .cone false (0)) :=
  by decide +kernel
example : checkLeft (unitState 200 4 69425 2799550 188 .tangent true (0)) 1365 69710 = some (unitState 200 3 1365 137770 188 .cone true (0)) :=
  by decide +kernel
example : checkLeft (unitState 200 3 1365 137770 188 .cone true (0)) 0 5402 = some (unitState 200 2 0 6767 0 .cone true (0)) :=
  by decide +kernel
example : Terminal.check (unitState 200 2 0 6767 0 .cone true (0)) .square = true := by decide +kernel

example : (RootStep.mk false 2799551 69989 (unitBlocks 193) (749) 0).check ⟨5,200,2869540⟩ =
    some ((unitState 5 199 2799551 69410 193 .enhanced false (749)), (unitState 200 4 69410 2799551 193 .tangent true (0))) := by decide +kernel
example : checkLeft (unitState 5 199 2799551 69410 193 .enhanced false (749)) 2731076 67472 = some (unitState 5 198 2731076 135947 193 .cone false (0)) :=
  by decide +kernel
example : checkLeft (unitState 5 198 2731076 135947 193 .cone false (0)) 2663892 133502 = some (unitState 5 197 2663892 200686 0 .cone false (0)) :=
  by decide +kernel
example : checkLeft (unitState 200 4 69410 2799551 193 .tangent true (0)) 1361 70307 = some (unitState 200 3 1361 138356 193 .cone true (0)) :=
  by decide +kernel
example : checkLeft (unitState 200 3 1361 138356 193 .cone true (0)) 0 5406 = some (unitState 200 2 0 6767 0 .cone true (0)) :=
  by decide +kernel
example : Terminal.check (unitState 200 2 0 6767 0 .cone true (0)) .square = true := by decide +kernel

example : (RootStep.mk false 2855276 71027 (unitBlocks 160) (-928) 0).check ⟨5,201,2926303⟩ =
    some ((unitState 5 200 2855276 70547 160 .enhanced false (-928)), (unitState 201 4 70547 2855276 160 .tangent true (0))) := by decide +kernel
example : checkLeft (unitState 5 200 2855276 70547 160 .enhanced false (-928)) 2785640 69147 = some (unitState 5 199 2785640 138783 160 .cone false (0)) :=
  by decide +kernel
example : checkLeft (unitState 5 199 2785640 138783 160 .cone false (0)) 2717544 135818 = some (unitState 5 198 2717544 203914 0 .cone false (0)) :=
  by decide +kernel
example : checkLeft (unitState 201 4 70547 2855276 160 .tangent true (0)) 1377 70974 = some (unitState 201 3 1377 140144 160 .cone true (0)) :=
  by decide +kernel
example : checkLeft (unitState 201 3 1377 140144 160 .cone true (0)) 1 5324 = some (unitState 201 2 1 6700 0 .cone true (0)) :=
  by decide +kernel
example : Terminal.check (unitState 201 2 1 6700 0 .cone true (0)) .square = true := by decide +kernel

example : (RootStep.mk false 2855277 71027 (unitBlocks 165) (78) 0).check ⟨5,201,2926304⟩ =
    some ((unitState 5 200 2855277 70532 165 .enhanced false (78)), (unitState 201 4 70532 2855277 165 .tangent true (0))) := by decide +kernel
example : checkLeft (unitState 5 200 2855277 70532 165 .enhanced false (78)) 2785640 69131 = some (unitState 5 199 2785640 138768 165 .cone false (0)) :=
  by decide +kernel
example : checkLeft (unitState 5 199 2785640 138768 165 .cone false (0)) 2717544 135818 = some (unitState 5 198 2717544 203914 0 .cone false (0)) :=
  by decide +kernel
example : checkLeft (unitState 201 4 70532 2855277 165 .tangent true (0)) 1377 70974 = some (unitState 201 3 1377 140129 165 .cone true (0)) :=
  by decide +kernel
example : checkLeft (unitState 201 3 1377 140129 165 .cone true (0)) 1 5324 = some (unitState 201 2 1 6700 0 .cone true (0)) :=
  by decide +kernel
example : Terminal.check (unitState 201 2 1 6700 0 .cone true (0)) .square = true := by decide +kernel

private def internalCount : MixedPath → ℕ
  | .split _ _ next => 1 + internalCount next
  | _ => 0

set_option maxHeartbeats 6000000 in
example : Bridge.records.length = 249 ∧
    (Bridge.records.map (fun z => internalCount z.left + internalCount z.right)).sum = 11766 :=
  by decide +kernel
