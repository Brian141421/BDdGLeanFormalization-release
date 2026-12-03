module

public import BDdGLeanFormalization.GeneralDegree.Replay
import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.SmallBlocks.Pilots
@[expose] public section
set_option maxRecDepth 8192

def root_5000_1304624092 : RootRecord where
  key := ⟨4, 5000, 1304624092⟩
  split := ⟨false, 1303581227, 1042865, [⟨.five, 54⟩, ⟨.two, 1⟩], (-4659), 0⟩
  left :=
    .split (⟨4, 4999, 1303581227, 1042699, [⟨.five, 54⟩, ⟨.two, 1⟩], .enhanced, false, (-4659)⟩) (⟨1302539440, 1040717, 0⟩) $
    .split (⟨4, 4998, 1302539440, 2082504, [⟨.five, 54⟩, ⟨.two, 1⟩], .cone, false, 0⟩) (⟨1301504190, 2062330, 0⟩) $
    .terminal (⟨4, 4997, 1301504190, 3097580, [], .cone, false, 0⟩) .funnel4
  right :=
    .split (⟨5000, 3, 1042699, 1303581227, [⟨.five, 54⟩, ⟨.two, 1⟩], .tangent, true, 0⟩) (⟨0, 3126302, 0⟩) $
    .terminal (⟨5000, 2, 0, 4169001, [⟨.five, 54⟩, ⟨.two, 1⟩], .cone, true, 0⟩) (.groupedSquare [54, 1])

-- The intended checker is the original one, not a substitute.
private theorem root_5000_1304624092_checked_impl : root_5000_1304624092.check root_5000_1304624092.key [] = true := by decide +kernel
theorem root_5000_1304624092_checked : root_5000_1304624092.check root_5000_1304624092.key [] = true := root_5000_1304624092_checked_impl

def root_5000_1304624093 : RootRecord where
  key := ⟨4, 5000, 1304624093⟩
  split := ⟨false, 1303581228, 1042865, [⟨.five, 54⟩, ⟨.two, 3⟩], 15342, 0⟩
  left :=
    .split (⟨4, 4999, 1303581228, 1042691, [⟨.five, 54⟩, ⟨.two, 3⟩], .enhanced, false, 15342⟩) (⟨1302539440, 1040708, 0⟩) $
    .split (⟨4, 4998, 1302539440, 2082496, [⟨.five, 54⟩, ⟨.two, 3⟩], .cone, false, 0⟩) (⟨1301504190, 2062330, 0⟩) $
    .terminal (⟨4, 4997, 1301504190, 3097580, [], .cone, false, 0⟩) .funnel4
  right :=
    .split (⟨5000, 3, 1042691, 1303581228, [⟨.five, 54⟩, ⟨.two, 3⟩], .tangent, true, 0⟩) (⟨0, 3126302, 0⟩) $
    .terminal (⟨5000, 2, 0, 4168993, [⟨.five, 54⟩, ⟨.two, 3⟩], .cone, true, 0⟩) (.groupedSquare [54, 3])

-- The intended checker is the original one, not a substitute.
private theorem root_5000_1304624093_checked_impl : root_5000_1304624093.check root_5000_1304624093.key [] = true := by decide +kernel
theorem root_5000_1304624093_checked : root_5000_1304624093.check root_5000_1304624093.key [] = true := root_5000_1304624093_checked_impl

def root_5001_1305406514 : RootRecord where
  key := ⟨4, 5001, 1305406514⟩
  split := ⟨false, 1304363232, 1043282, [⟨.five, 210⟩, ⟨.two, 1⟩], (-11185), 0⟩
  left :=
    .split (⟨4, 5000, 1304363232, 1042648, [⟨.five, 210⟩, ⟨.two, 1⟩], .enhanced, false, (-11185)⟩) (⟨1303321250, 1040002, 0⟩) $
    .split (⟨4, 4999, 1303321250, 2081984, [⟨.five, 210⟩, ⟨.two, 1⟩], .cone, false, 0⟩) (⟨1302284491, 2065554, 0⟩) $
    .terminal (⟨4, 4998, 1302284491, 3102313, [], .cone, false, 0⟩) .funnel4
  right :=
    .split (⟨5001, 3, 1042648, 1304363232, [⟨.five, 210⟩, ⟨.two, 1⟩], .tangent, true, 0⟩) (⟨1, 3124219, 0⟩) $
    .terminal (⟨5001, 2, 1, 4166866, [⟨.five, 210⟩, ⟨.two, 1⟩], .cone, true, 0⟩) (.groupedSquare [210, 1])

-- The intended checker is the original one, not a substitute.
private theorem root_5001_1305406514_checked_impl : root_5001_1305406514.check root_5001_1305406514.key [] = true := by decide +kernel
theorem root_5001_1305406514_checked : root_5001_1305406514.check root_5001_1305406514.key [] = true := root_5001_1305406514_checked_impl

def root_5001_1305406515 : RootRecord where
  key := ⟨4, 5001, 1305406515⟩
  split := ⟨false, 1304363233, 1043282, [⟨.five, 210⟩, ⟨.two, 3⟩], 8820, 0⟩
  left :=
    .split (⟨4, 5000, 1304363233, 1042640, [⟨.five, 210⟩, ⟨.two, 3⟩], .enhanced, false, 8820⟩) (⟨1303321250, 1039993, 0⟩) $
    .split (⟨4, 4999, 1303321250, 2081976, [⟨.five, 210⟩, ⟨.two, 3⟩], .cone, false, 0⟩) (⟨1302284491, 2065554, 0⟩) $
    .terminal (⟨4, 4998, 1302284491, 3102313, [], .cone, false, 0⟩) .funnel4
  right :=
    .split (⟨5001, 3, 1042640, 1304363233, [⟨.five, 210⟩, ⟨.two, 3⟩], .tangent, true, 0⟩) (⟨1, 3124219, 0⟩) $
    .terminal (⟨5001, 2, 1, 4166858, [⟨.five, 210⟩, ⟨.two, 3⟩], .cone, true, 0⟩) (.groupedSquare [210, 3])

-- The intended checker is the original one, not a substitute.
private theorem root_5001_1305406515_checked_impl : root_5001_1305406515.check root_5001_1305406515.key [] = true := by decide +kernel
theorem root_5001_1305406515_checked : root_5001_1305406515.check root_5001_1305406515.key [] = true := root_5001_1305406515_checked_impl

def root_5002_1306189249 : RootRecord where
  key := ⟨4, 5002, 1306189249⟩
  split := ⟨false, 1305145550, 1043699, [⟨.five, 115⟩, ⟨.two, 4⟩], (-13024), 0⟩
  left :=
    .split (⟨4, 5001, 1305145550, 1043338, [⟨.five, 115⟩, ⟨.two, 4⟩], .enhanced, false, (-13024)⟩) (⟨1304104102, 1037840, 0⟩) $
    .split (⟨4, 5000, 1304104102, 2079288, [⟨.five, 115⟩, ⟨.two, 4⟩], .cone, false, 0⟩) (⟨1303071250, 2049616, 0⟩) $
    .terminal (⟨4, 4999, 1303071250, 3082468, [], .cone, false, 0⟩) .funnel4
  right :=
    .split (⟨5002, 3, 1043338, 1305145550, [⟨.five, 115⟩, ⟨.two, 4⟩], .tangent, true, 0⟩) (⟨0, 3128803, 0⟩) $
    .terminal (⟨5002, 2, 0, 4172141, [⟨.five, 115⟩, ⟨.two, 4⟩], .cone, true, 0⟩) (.groupedSquare [115, 4])

-- The intended checker is the original one, not a substitute.
private theorem root_5002_1306189249_checked_impl : root_5002_1306189249.check root_5002_1306189249.key [] = true := by decide +kernel
theorem root_5002_1306189249_checked : root_5002_1306189249.check root_5002_1306189249.key [] = true := root_5002_1306189249_checked_impl

def root_5002_1306189250 : RootRecord where
  key := ⟨4, 5002, 1306189250⟩
  split := ⟨false, 1305145551, 1043699, [⟨.five, 117⟩, ⟨.two, 1⟩], 6985, 0⟩
  left :=
    .split (⟨4, 5001, 1305145551, 1043344, [⟨.five, 117⟩, ⟨.two, 1⟩], .enhanced, false, 6985⟩) (⟨1304104102, 1037845, 0⟩) $
    .split (⟨4, 5000, 1304104102, 2079294, [⟨.five, 117⟩, ⟨.two, 1⟩], .cone, false, 0⟩) (⟨1303071250, 2049616, 0⟩) $
    .terminal (⟨4, 4999, 1303071250, 3082468, [], .cone, false, 0⟩) .funnel4
  right :=
    .split (⟨5002, 3, 1043344, 1305145551, [⟨.five, 117⟩, ⟨.two, 1⟩], .tangent, true, 0⟩) (⟨0, 3128803, 0⟩) $
    .terminal (⟨5002, 2, 0, 4172147, [⟨.five, 117⟩, ⟨.two, 1⟩], .cone, true, 0⟩) (.groupedSquare [117, 1])

-- The intended checker is the original one, not a substitute.
private theorem root_5002_1306189250_checked_impl : root_5002_1306189250.check root_5002_1306189250.key [] = true := by decide +kernel
theorem root_5002_1306189250_checked : root_5002_1306189250.check root_5002_1306189250.key [] = true := root_5002_1306189250_checked_impl

def root_5004_1307755658 : RootRecord where
  key := ⟨4, 5004, 1307755658⟩
  split := ⟨false, 1306711124, 1044534, [⟨.five, 2179⟩, ⟨.two, 4⟩], (-7634), 0⟩
  left :=
    .split (⟨4, 5003, 1306711124, 1037981, [⟨.five, 2179⟩, ⟨.two, 4⟩], .enhanced, false, (-7634)⟩) (⟨1305667931, 1035216, 0⟩) $
    .split (⟨4, 5002, 1305667931, 2078409, [⟨.five, 2179⟩, ⟨.two, 4⟩], .cone, false, 0⟩) (⟨1304634145, 2055229, 0⟩) $
    .terminal (⟨4, 5001, 1304634145, 3089015, [], .cone, false, 0⟩) .funnel4
  right :=
    .split (⟨5004, 3, 1037981, 1306711124, [⟨.five, 2179⟩, ⟨.two, 4⟩], .tangent, true, 0⟩) (⟨1, 3127969, 0⟩) $
    .terminal (⟨5004, 2, 1, 4165949, [⟨.five, 2179⟩, ⟨.two, 4⟩], .cone, true, 0⟩) (.groupedSquare [1660, 4])

-- The intended checker is the original one, not a substitute.
private theorem root_5004_1307755658_checked_impl : root_5004_1307755658.check root_5004_1307755658.key [] = true := by decide +kernel
theorem root_5004_1307755658_checked : root_5004_1307755658.check root_5004_1307755658.key [] = true := root_5004_1307755658_checked_impl

def root_5004_1307755659 : RootRecord where
  key := ⟨4, 5004, 1307755659⟩
  split := ⟨false, 1306711125, 1044534, [⟨.five, 2181⟩, ⟨.two, 1⟩], 12383, 0⟩
  left :=
    .split (⟨4, 5003, 1306711125, 1037987, [⟨.five, 2181⟩, ⟨.two, 1⟩], .enhanced, false, 12383⟩) (⟨1305667931, 1035221, 0⟩) $
    .split (⟨4, 5002, 1305667931, 2078415, [⟨.five, 2181⟩, ⟨.two, 1⟩], .cone, false, 0⟩) (⟨1304634145, 2055229, 0⟩) $
    .terminal (⟨4, 5001, 1304634145, 3089015, [], .cone, false, 0⟩) .funnel4
  right :=
    .split (⟨5004, 3, 1037987, 1306711125, [⟨.five, 2181⟩, ⟨.two, 1⟩], .tangent, true, 0⟩) (⟨1, 3127969, 0⟩) $
    .terminal (⟨5004, 2, 1, 4165955, [⟨.five, 2181⟩, ⟨.two, 1⟩], .cone, true, 0⟩) (.groupedSquare [1664, 1])

-- The intended checker is the original one, not a substitute.
private theorem root_5004_1307755659_checked_impl : root_5004_1307755659.check root_5004_1307755659.key [] = true := by decide +kernel
theorem root_5004_1307755659_checked : root_5004_1307755659.check root_5004_1307755659.key [] = true := root_5004_1307755659_checked_impl

def records : List RootRecord := [root_5000_1304624092, root_5000_1304624093, root_5001_1305406514, root_5001_1305406515, root_5002_1306189249, root_5002_1306189250, root_5004_1307755658, root_5004_1307755659]

end
end BDD.GeneralDegree.SmallBlocks.Pilots
