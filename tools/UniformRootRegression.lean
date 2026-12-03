import BDdGLeanFormalization.GeneralDegree.UniformRoot

open BDD.GeneralDegree BDD.GeneralDegree.UniformRoot BDD.GeneralDegree.UnitTransfer

section
variable (K : Type*) [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK)

private theorem pilot (hComp : BDD.Computations.ComputeOK) {k d r : ℕ} (hk : 6 ≤ k) (hkd : k ≤ d) (hd : 260 ≤ d)
    (hr : (RootKey.mk k d r).critical) : AchievesRoot K ⟨k,d,r⟩ :=
  achieves_of_computations hComp hk ((uniform_range_iff hk).mpr ⟨hkd,hd,hr⟩)

example : AchievesRoot K ⟨6,260,297778669⟩ :=
  pilot K hc (k := 6) (d := 260) (r := 297778669) (by decide) (by decide) (by decide) (Or.inl (by rw [floorOrder,← replayCapacity_eq]; decide +kernel))
example : AchievesRoot K ⟨6,260,297778670⟩ :=
  pilot K hc (k := 6) (d := 260) (r := 297778670) (by decide) (by decide) (by decide) (Or.inr (by rw [ceilOrder,← replayCapacity_eq]; decide +kernel))
example : AchievesRoot K ⟨7,260,9736430400⟩ :=
  pilot K hc (k := 7) (d := 260) (r := 9736430400) (by decide) (by decide) (by decide) (Or.inl (by rw [floorOrder,← replayCapacity_eq]; decide +kernel))
example : AchievesRoot K ⟨7,260,9736430401⟩ :=
  pilot K hc (k := 7) (d := 260) (r := 9736430401) (by decide) (by decide) (by decide) (Or.inr (by rw [ceilOrder,← replayCapacity_eq]; decide +kernel))
example : AchievesRoot K ⟨8,260,285418708286⟩ :=
  pilot K hc (k := 8) (d := 260) (r := 285418708286) (by decide) (by decide) (by decide) (Or.inl (by rw [floorOrder,← replayCapacity_eq]; decide +kernel))
example : AchievesRoot K ⟨8,260,285418708287⟩ :=
  pilot K hc (k := 8) (d := 260) (r := 285418708287) (by decide) (by decide) (by decide) (Or.inr (by rw [ceilOrder,← replayCapacity_eq]; decide +kernel))

example (r : ℕ) :
    fullGenericRank K 258 519 r = min (r*tangentSize 259 260) (capacity 259 260) :=
  profile_of_computations hc (k := 259) (d := 260) (by decide) (by decide) (by decide) r

example (r : ℕ) :
    fullGenericRank K 259 520 r = min (r*tangentSize 260 260) (capacity 260 260) :=
  large_profile (k := 260) (d := 260) (by decide) (by decide) r

example (r : ℕ) :
    fullGenericRank K 299 800 r = min (r*tangentSize 300 500) (capacity 300 500) :=
  large_profile (k := 300) (d := 500) (by decide) (by decide) r

example : AchievesRoot K ⟨8,268,351448265970⟩ :=
  pilot K hc (k := 8) (d := 268) (r := 351448265970) (by decide) (by decide) (by decide) (Or.inl (by rw [floorOrder,← replayCapacity_eq]; decide +kernel))
end

example : rootUnits 8 268 351448265970 = 0 := by decide +kernel
example : rootOffset 8 268 351448265970 = 0 := by
  rw [rootOffset,← replayCapacity_eq]
  decide +kernel
example : unitBlocks 0 = [] := rfl

example : (RightSystem.mk 25 [(2,3),(1,3),(0,3)] 16 0).rect = true := by
  apply rect_of_total (u := 3)
  · simp
  · simp
  · decide +kernel
  · decide +kernel

example : (RightSystem.mk 10 [(0,3),(0,5)] 0 (-10)).rect = true := by decide +kernel
example : (RightSystem.mk 15 [(2,3),(1,3)] 6 0).rect = false := by decide +kernel

private def sizes (q h : ℕ) (tag : GroupTag) : List ℕ :=
  [tangentSize (q-1) h,q,h+1,(removalProjection q h tag).right].insertionSort (· ≥ ·)

example : sizes 6 259 .enhanced = [1296,781,260,6] := by decide +kernel
example : sizes 7 259 .enhanced = [1555,781,260,7] := by decide +kernel
example : sizes 260 5 .tangent = [3887,1296,260,6] := by decide +kernel
example : sizes 260 6 .tangent = [4664,1555,260,7] := by decide +kernel
example : sizes 260 4 .cone = [1037,260,15,5] := by decide +kernel
example : sizes 260 5 .cone = [1296,260,18,6] := by decide +kernel
