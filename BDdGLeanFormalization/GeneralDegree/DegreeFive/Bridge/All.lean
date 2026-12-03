module

public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch00
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch01
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch02
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch03
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch04
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch05
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch06
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch07
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch08
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch09
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch10
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch11
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch12
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch13
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch14
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch15
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch16
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch17
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch18
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch19
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch20
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch21
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch22
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch23
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch24
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch25
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch26
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch27
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch28
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch29
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch30
public import BDdGLeanFormalization.GeneralDegree.DegreeFive.Bridge.Batch31

public import BDdGLeanFormalization.GeneralDegree.Arithmetic

namespace BDD.GeneralDegree.DegreeFive.Bridge

@[expose] public section

def batches : List (List RootRecord) := [records00, records01, records02, records03, records04, records05, records06, records07, records08, records09, records10, records11, records12, records13, records14, records15, records16, records17, records18, records19, records20, records21, records22, records23, records24, records25, records26, records27, records28, records29, records30, records31]
def records : List RootRecord := batches.flatten

theorem all_checked : records.all RootRecord.degreeFiveChecked = true := by
  simp [records,batches,List.all_append,records00_checked,records01_checked,records02_checked,records03_checked,records04_checked,records05_checked,records06_checked,records07_checked,records08_checked,records09_checked,records10_checked,records11_checked,records12_checked,records13_checked,records14_checked,records15_checked,records16_checked,records17_checked,records18_checked,records19_checked,records20_checked,records21_checked,records22_checked,records23_checked,records24_checked,records25_checked,records26_checked,records27_checked,records28_checked,records29_checked,records30_checked,records31_checked]

def fastCriticalKeys5 (d : ℕ) : List RootKey :=
  let n := replayCapacity 5 d
  let t := tangentSize 5 d
  let lo := n/t
  let hi := (n+t-1)/t
  ⟨5,d,lo⟩ :: if lo=hi then [] else [⟨5,d,hi⟩]

theorem fastCriticalKeys5_eq (d : ℕ) : fastCriticalKeys5 d = criticalKeys 5 d := by
  simp only [fastCriticalKeys5,criticalKeys,replayCapacity_eq,floorOrder,ceilOrder]
  split <;> simp_all

def expectedKeys : List RootKey :=
  (List.range 125).flatMap (fun i => fastCriticalKeys5 (75+i))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem keys_exact : records.map RootRecord.key = expectedKeys := by decide +kernel

theorem key_mem {d r : ℕ} (hd : 75 ≤ d) (hu : d < 200)
    (hr : (RootKey.mk 5 d r).critical) : (RootKey.mk 5 d r) ∈ expectedKeys := by
  apply List.mem_flatMap.mpr
  refine ⟨d-75,List.mem_range.mpr (by omega),?_⟩
  rw [show 75+(d-75)=d by omega,fastCriticalKeys5_eq,mem_criticalKeys]
  exact ⟨rfl,rfl,hr⟩

theorem verified_record {d r : ℕ} (hd : 75 ≤ d) (hu : d < 200)
    (hr : (RootKey.mk 5 d r).critical) :
    ∃ z ∈ records, z.key = ⟨5,d,r⟩ ∧ z.degreeFiveChecked = true := by
  have hm := key_mem hd hu hr
  rw [← keys_exact] at hm
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hm
  exact ⟨z,hz,he,List.all_eq_true.mp all_checked z hz⟩

end
end BDD.GeneralDegree.DegreeFive.Bridge
