module

public import BDdGLeanFormalization.GeneralDegree.QuarticUniform.Uniform
import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.SmallBlocks.QuarticUniformRegression
@[expose] public section

open BDD.GeneralDegree.QuarticUniform

set_option maxRecDepth 8192

def root_5000_1304624092 : RootRecord where
  key := ⟨4, 5000, 1304624092⟩
  split := ⟨false, 1303581227, 1042865, blocks 54 1, (-4659), 0⟩
  left :=
    .split ⟨4, 4999, 1303581227, 1042699, blocks 54 1, .enhanced, false, (-4659)⟩ ⟨1302539440, 1040717, 0⟩ $
    .split ⟨4, 4998, 1302539440, 2082504, blocks 54 1, .cone, false, (0)⟩ ⟨1301504190, 2062330, 0⟩ $
    .terminal ⟨4, 4997, 1301504190, 3097580, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨5000, 3, 1042699, 1303581227, blocks 54 1, .tangent, true, (0)⟩ ⟨0, 3126302, 0⟩ $
    .terminal ⟨5000, 2, 0, 4169001, blocks 54 1, .cone, true, (0)⟩ (.groupedSquare [54, 1])

example : root_5000_1304624092.check root_5000_1304624092.key [] = true := by decide +kernel

def root_5000_1304624093 : RootRecord where
  key := ⟨4, 5000, 1304624093⟩
  split := ⟨false, 1303581228, 1042865, blocks 54 3, (15342), 0⟩
  left :=
    .split ⟨4, 4999, 1303581228, 1042691, blocks 54 3, .enhanced, false, (15342)⟩ ⟨1302539440, 1040708, 0⟩ $
    .split ⟨4, 4998, 1302539440, 2082496, blocks 54 3, .cone, false, (0)⟩ ⟨1301504190, 2062330, 0⟩ $
    .terminal ⟨4, 4997, 1301504190, 3097580, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨5000, 3, 1042691, 1303581228, blocks 54 3, .tangent, true, (0)⟩ ⟨0, 3126302, 0⟩ $
    .terminal ⟨5000, 2, 0, 4168993, blocks 54 3, .cone, true, (0)⟩ (.groupedSquare [54, 3])

example : root_5000_1304624093.check root_5000_1304624093.key [] = true := by decide +kernel

def root_5001_1305406514 : RootRecord where
  key := ⟨4, 5001, 1305406514⟩
  split := ⟨false, 1304363232, 1043282, blocks 210 1, (-11185), 0⟩
  left :=
    .split ⟨4, 5000, 1304363232, 1042648, blocks 210 1, .enhanced, false, (-11185)⟩ ⟨1303321250, 1040002, 0⟩ $
    .split ⟨4, 4999, 1303321250, 2081984, blocks 210 1, .cone, false, (0)⟩ ⟨1302284491, 2065554, 0⟩ $
    .terminal ⟨4, 4998, 1302284491, 3102313, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨5001, 3, 1042648, 1304363232, blocks 210 1, .tangent, true, (0)⟩ ⟨1, 3124219, 0⟩ $
    .terminal ⟨5001, 2, 1, 4166866, blocks 210 1, .cone, true, (0)⟩ (.groupedSquare [210, 1])

example : root_5001_1305406514.check root_5001_1305406514.key [] = true := by decide +kernel

def root_5001_1305406515 : RootRecord where
  key := ⟨4, 5001, 1305406515⟩
  split := ⟨false, 1304363233, 1043282, blocks 210 3, (8820), 0⟩
  left :=
    .split ⟨4, 5000, 1304363233, 1042640, blocks 210 3, .enhanced, false, (8820)⟩ ⟨1303321250, 1039993, 0⟩ $
    .split ⟨4, 4999, 1303321250, 2081976, blocks 210 3, .cone, false, (0)⟩ ⟨1302284491, 2065554, 0⟩ $
    .terminal ⟨4, 4998, 1302284491, 3102313, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨5001, 3, 1042640, 1304363233, blocks 210 3, .tangent, true, (0)⟩ ⟨1, 3124219, 0⟩ $
    .terminal ⟨5001, 2, 1, 4166858, blocks 210 3, .cone, true, (0)⟩ (.groupedSquare [210, 3])

example : root_5001_1305406515.check root_5001_1305406515.key [] = true := by decide +kernel

def root_5002_1306189249 : RootRecord where
  key := ⟨4, 5002, 1306189249⟩
  split := ⟨false, 1305145550, 1043699, blocks 115 4, (-13024), 0⟩
  left :=
    .split ⟨4, 5001, 1305145550, 1043338, blocks 115 4, .enhanced, false, (-13024)⟩ ⟨1304104102, 1037840, 0⟩ $
    .split ⟨4, 5000, 1304104102, 2079288, blocks 115 4, .cone, false, (0)⟩ ⟨1303071250, 2049616, 0⟩ $
    .terminal ⟨4, 4999, 1303071250, 3082468, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨5002, 3, 1043338, 1305145550, blocks 115 4, .tangent, true, (0)⟩ ⟨0, 3128803, 0⟩ $
    .terminal ⟨5002, 2, 0, 4172141, blocks 115 4, .cone, true, (0)⟩ (.groupedSquare [115, 4])

example : root_5002_1306189249.check root_5002_1306189249.key [] = true := by decide +kernel

def root_5002_1306189250 : RootRecord where
  key := ⟨4, 5002, 1306189250⟩
  split := ⟨false, 1305145551, 1043699, blocks 117 1, (6985), 0⟩
  left :=
    .split ⟨4, 5001, 1305145551, 1043344, blocks 117 1, .enhanced, false, (6985)⟩ ⟨1304104102, 1037845, 0⟩ $
    .split ⟨4, 5000, 1304104102, 2079294, blocks 117 1, .cone, false, (0)⟩ ⟨1303071250, 2049616, 0⟩ $
    .terminal ⟨4, 4999, 1303071250, 3082468, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨5002, 3, 1043344, 1305145551, blocks 117 1, .tangent, true, (0)⟩ ⟨0, 3128803, 0⟩ $
    .terminal ⟨5002, 2, 0, 4172147, blocks 117 1, .cone, true, (0)⟩ (.groupedSquare [117, 1])

example : root_5002_1306189250.check root_5002_1306189250.key [] = true := by decide +kernel

def root_5003_1306972297 : RootRecord where
  key := ⟨4, 5003, 1306972297⟩
  split := ⟨false, 1305928180, 1044117, blocks 2774 0, (-11424), 0⟩
  left :=
    .split ⟨4, 5002, 1305928180, 1035795, blocks 2774 0, .enhanced, false, (-11424)⟩ ⟨1304889247, 1021505, 0⟩ $
    .split ⟨4, 5001, 1304889247, 2060438, blocks 2774 0, .cone, false, (0)⟩ ⟨1303852385, 2049504, 0⟩ $
    .terminal ⟨4, 5000, 1303852385, 3086366, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨5003, 3, 1035795, 1305928180, blocks 2774 0, .tangent, true, (0)⟩ ⟨0, 3130053, 0⟩ $
    .terminal ⟨5003, 2, 0, 4165848, blocks 2774 0, .cone, true, (0)⟩ (.groupedSquare [1665])

example : root_5003_1306972297.check root_5003_1306972297.key [] = true := by decide +kernel

def root_5004_1307755658 : RootRecord where
  key := ⟨4, 5004, 1307755658⟩
  split := ⟨false, 1306711124, 1044534, blocks 2179 4, (-7634), 0⟩
  left :=
    .split ⟨4, 5003, 1306711124, 1037981, blocks 2179 4, .enhanced, false, (-7634)⟩ ⟨1305667931, 1035216, 0⟩ $
    .split ⟨4, 5002, 1305667931, 2078409, blocks 2179 4, .cone, false, (0)⟩ ⟨1304634145, 2055229, 0⟩ $
    .terminal ⟨4, 5001, 1304634145, 3089015, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨5004, 3, 1037981, 1306711124, blocks 2179 4, .tangent, true, (0)⟩ ⟨1, 3127969, 0⟩ $
    .terminal ⟨5004, 2, 1, 4165949, blocks 2179 4, .cone, true, (0)⟩ (.groupedSquare [1660, 4])

example : root_5004_1307755658.check root_5004_1307755658.key [] = true := by decide +kernel

def root_5004_1307755659 : RootRecord where
  key := ⟨4, 5004, 1307755659⟩
  split := ⟨false, 1306711125, 1044534, blocks 2181 1, (12383), 0⟩
  left :=
    .split ⟨4, 5003, 1306711125, 1037987, blocks 2181 1, .enhanced, false, (12383)⟩ ⟨1305667931, 1035221, 0⟩ $
    .split ⟨4, 5002, 1305667931, 2078415, blocks 2181 1, .cone, false, (0)⟩ ⟨1304634145, 2055229, 0⟩ $
    .terminal ⟨4, 5001, 1304634145, 3089015, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨5004, 3, 1037987, 1306711125, blocks 2181 1, .tangent, true, (0)⟩ ⟨1, 3127969, 0⟩ $
    .terminal ⟨5004, 2, 1, 4165955, blocks 2181 1, .cone, true, (0)⟩ (.groupedSquare [1664, 1])

example : root_5004_1307755659.check root_5004_1307755659.key [] = true := by decide +kernel

def root_1000000000000_10416666666768229166667005859375000 : RootRecord where
  key := ⟨4, 1000000000000, 10416666666768229166667005859375000⟩
  split := ⟨false, 10416666666726562500000099609374999, 41666666666906250000001, blocks 360937499998 3, (-1744140625001), 0⟩
  left :=
    .split ⟨4, 999999999999, 10416666666726562500000099609374999, 41666666665823437499995, blocks 360937499998 3, .enhanced, false, (-1744140625001)⟩ ⟨10416666666684895833333638020833333, 41666666664739453124997, 0⟩ $
    .split ⟨4, 999999999998, 10416666666684895833333638020833333, 83333333331201041666663, blocks 360937499998 3, .cone, false, (0)⟩ ⟨10416666666643229166668671874999996, 83333333326963541666685, 0⟩ $
    .terminal ⟨4, 999999999997, 10416666666643229166668671874999996, 124999999991929687500022, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨1000000000000, 3, 41666666665823437499995, 10416666666726562500000099609374999, blocks 360937499998 3, .tangent, true, (0)⟩ ⟨0, 125000000000260416666666, 0⟩ $
    .terminal ⟨1000000000000, 2, 0, 166666666666083854166661, blocks 360937499998 3, .cone, true, (0)⟩ (.groupedSquare [333333333327, 3])

example : root_1000000000000_10416666666768229166667005859375000.check root_1000000000000_10416666666768229166667005859375000.key [] = true := by decide +kernel

def root_1000000000000_10416666666768229166667005859375001 : RootRecord where
  key := ⟨4, 1000000000000, 10416666666768229166667005859375001⟩
  split := ⟨false, 10416666666726562500000099609375000, 41666666666906250000001, blocks 360937500000 0, (2255859375000), 0⟩
  left :=
    .split ⟨4, 999999999999, 10416666666726562500000099609375000, 41666666665823437500001, blocks 360937500000 0, .enhanced, false, (2255859375000)⟩ ⟨10416666666684895833333638020833333, 41666666664739453125002, 0⟩ $
    .split ⟨4, 999999999998, 10416666666684895833333638020833333, 83333333331201041666669, blocks 360937500000 0, .cone, false, (0)⟩ ⟨10416666666643229166668671874999996, 83333333326963541666685, 0⟩ $
    .terminal ⟨4, 999999999997, 10416666666643229166668671874999996, 124999999991929687500022, blocks 0 0, .cone, false, (0)⟩ .funnel4
  right :=
    .split ⟨1000000000000, 3, 41666666665823437500001, 10416666666726562500000099609375000, blocks 360937500000 0, .tangent, true, (0)⟩ ⟨0, 125000000000260416666666, 0⟩ $
    .terminal ⟨1000000000000, 2, 0, 166666666666083854166667, blocks 360937500000 0, .cone, true, (0)⟩ (.groupedSquare [333333333331])

example : root_1000000000000_10416666666768229166667005859375001.check root_1000000000000_10416666666768229166667005859375001.key [] = true := by decide +kernel

example : ∃ u v : ℕ, 0 = 5*u+2*v ∧ v ≤ 4 :=
  loss_decompose 0 (by decide) (by decide)

example : ∃ u v : ℕ, 2 = 5*u+2*v ∧ v ≤ 4 :=
  loss_decompose 2 (by decide) (by decide)

example : ∃ u v : ℕ, 4 = 5*u+2*v ∧ v ≤ 4 :=
  loss_decompose 4 (by decide) (by decide)

example : ∃ u v : ℕ, 5 = 5*u+2*v ∧ v ≤ 4 :=
  loss_decompose 5 (by decide) (by decide)

example : ∃ u v : ℕ, 6 = 5*u+2*v ∧ v ≤ 4 :=
  loss_decompose 6 (by decide) (by decide)

example : ∃ u v : ℕ, 7 = 5*u+2*v ∧ v ≤ 4 :=
  loss_decompose 7 (by decide) (by decide)

example : ∃ u v : ℕ, 8 = 5*u+2*v ∧ v ≤ 4 :=
  loss_decompose 8 (by decide) (by decide)

example : correction 1 = 1 := by decide +kernel
example : correction 3 = 1 := by decide +kernel
example : correction 0 = 0 := by decide +kernel
example : correction 2 = 0 := by decide +kernel

section
variable {K : Type*} [Field K] [CharZero K] (hc : BDD.Computations.ComputeOK)

example (r : ℕ) : fullGenericRank K 3 5004 r = min (r*tangentSize 4 5000) (capacity 4 5000) :=
  profile_of_computations hc (d := 5000) (by decide) r

example (d : ℕ) (hd : 5000 ≤ d) :
    AchievesRoot K ⟨4,d,ceilOrder 4 d⟩ :=
  UniformRoot.achieves_all_of_computations hc ⟨show 4 ≤ 4 by decide, show 4 ≤ d by omega, hd, Or.inr rfl⟩

example : AchievesRoot K ⟨5,75,floorOrder 5 75⟩ :=
  UniformRoot.achieves_all_of_computations hc ⟨by decide, by decide, by decide, Or.inl rfl⟩

example : AchievesRoot K ⟨6,260,ceilOrder 6 260⟩ :=
  UniformRoot.achieves_all_of_computations hc ⟨by decide, by decide, by decide, Or.inr rfl⟩

end

end
end BDD.GeneralDegree.SmallBlocks.QuarticUniformRegression
