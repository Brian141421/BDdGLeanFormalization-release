module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Core

public import BDdGLeanFormalization.GeneralDegree.Replay
import Mathlib.Tactic
import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.Multiway.Pilots
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def root_4_39_786_key : RootKey := ⟨4, 39, 786⟩
def root_4_39_786_step : RootStep := ⟨true, 73, 713, [⟨.reverseMulti 3, 1⟩], (-2), (-6)⟩
def root_4_39_786_left : MixedState := ⟨39, 3, 73, 710, [⟨.reverseMulti 3, 1⟩], .enhanced, false, (-2)⟩
def root_4_39_786_right : MixedState := ⟨4, 38, 710, 73, [⟨.reverseMulti 3, 1⟩], .tangent, true, (-6)⟩
theorem root_4_39_786_checked : root_4_39_786_step.check root_4_39_786_key = some (root_4_39_786_left, root_4_39_786_right) := by decide +kernel

def root_4_39_786_left_split : InternalStep := ⟨1, 175, (0)⟩
def root_4_39_786_left_child : MixedState := ⟨39, 2, 1, 247, [], .cone, false, (0)⟩
def root_4_39_786_left_system : RightSystem := ⟨10660, [(72, 115), (1, 39), (535, 4), (1, 24)], 175, (-2)⟩
theorem root_4_39_786_left_rect : root_4_39_786_left_system.rect = false := by decide +kernel
theorem root_4_39_786_left_split_rejected : root_4_39_786_left_split.check root_4_39_786_left = none := by decide +kernel

def root_4_39_786_right_split : InternalStep := ⟨646, 65, (0)⟩
def root_4_39_786_right_child : MixedState := ⟨4, 37, 646, 129, [⟨.reverseMulti 3, 1⟩], .cone, true, (0)⟩
def root_4_39_786_right_system : RightSystem := ⟨10660, [(64, 115), (646, 4), (8, 39), (1, 333)], 65, (-6)⟩
theorem root_4_39_786_right_rect : root_4_39_786_right_system.rect = false := by decide +kernel
theorem root_4_39_786_right_split_rejected : root_4_39_786_right_split.check root_4_39_786_right = none := by decide +kernel

def root_4_40_843_key : RootKey := ⟨4, 40, 843⟩
def root_4_40_843_step : RootStep := ⟨false, 766, 77, [⟨.multi 5, 1⟩], (-28), (0)⟩
def root_4_40_843_left : MixedState := ⟨4, 39, 766, 72, [⟨.multi 5, 1⟩], .enhanced, false, (-28)⟩
def root_4_40_843_right : MixedState := ⟨40, 3, 72, 766, [⟨.multi 5, 1⟩], .tangent, true, (0)⟩
theorem root_4_40_843_checked : root_4_40_843_step.check root_4_40_843_key = some (root_4_40_843_left, root_4_40_843_right) := by decide +kernel

def root_4_40_843_left_split : InternalStep := ⟨702, 52, (0)⟩
def root_4_40_843_left_child : MixedState := ⟨4, 38, 702, 116, [], .cone, false, (0)⟩
def root_4_40_843_left_system : RightSystem := ⟨11480, [(64, 118), (702, 4), (20, 40), (1, 240)], 52, (-28)⟩
theorem root_4_40_843_left_rect : root_4_40_843_left_system.rect = false := by decide +kernel
theorem root_4_40_843_left_split_rejected : root_4_40_843_left_split.check root_4_40_843_left = none := by decide +kernel

def root_4_40_843_right_split : InternalStep := ⟨0, 210, (0)⟩
def root_4_40_843_right_child : MixedState := ⟨40, 2, 0, 282, [⟨.multi 5, 1⟩], .cone, true, (0)⟩
def root_4_40_843_right_system : RightSystem := ⟨11480, [(72, 118), (0, 40), (556, 4), (1, 550)], 210, (0)⟩
theorem root_4_40_843_right_rect : root_4_40_843_right_system.rect = false := by decide +kernel
theorem root_4_40_843_right_split_rejected : root_4_40_843_right_split.check root_4_40_843_right = none := by decide +kernel

def root_4_43_1031_key : RootKey := ⟨4, 43, 1031⟩
def root_4_43_1031_step : RootStep := ⟨false, 943, 88, [⟨.four, 2⟩, ⟨.multi 4, 1⟩], (-2), (0)⟩
def root_4_43_1031_left : MixedState := ⟨4, 42, 943, 80, [⟨.four, 2⟩, ⟨.multi 4, 1⟩], .enhanced, false, (-2)⟩
def root_4_43_1031_right : MixedState := ⟨43, 3, 80, 943, [⟨.four, 2⟩, ⟨.multi 4, 1⟩], .tangent, true, (0)⟩
theorem root_4_43_1031_checked : root_4_43_1031_step.check root_4_43_1031_key = some (root_4_43_1031_left, root_4_43_1031_right) := by decide +kernel

def root_4_43_1031_left_split : InternalStep := ⟨875, 42, (0)⟩
def root_4_43_1031_left_child : MixedState := ⟨4, 41, 875, 110, [], .cone, false, (0)⟩
def root_4_43_1031_left_system : RightSystem := ⟨14190, [(68, 127), (875, 4), (38, 43), (2, 90), (1, 196)], 42, (-2)⟩
theorem root_4_43_1031_left_rect : root_4_43_1031_left_system.rect = false := by decide +kernel
theorem root_4_43_1031_left_split_rejected : root_4_43_1031_left_split.check root_4_43_1031_left = none := by decide +kernel

def root_4_43_1031_right_split : InternalStep := ⟨0, 242, (0)⟩
def root_4_43_1031_right_child : MixedState := ⟨43, 2, 0, 322, [⟨.four, 2⟩, ⟨.multi 4, 1⟩], .cone, true, (0)⟩
def root_4_43_1031_right_system : RightSystem := ⟨14190, [(80, 127), (0, 43), (701, 4), (2, 250), (1, 484)], 242, (0)⟩
theorem root_4_43_1031_right_rect : root_4_43_1031_right_system.rect = false := by decide +kernel
theorem root_4_43_1031_right_split_rejected : root_4_43_1031_right_split.check root_4_43_1031_right = none := by decide +kernel

def root_4_53_1855_key : RootKey := ⟨4, 53, 1855⟩
def root_4_53_1855_step : RootStep := ⟨true, 130, 1725, [⟨.reverseMulti 4, 1⟩], (4), (101)⟩
def root_4_53_1855_left : MixedState := ⟨53, 3, 130, 1721, [⟨.reverseMulti 4, 1⟩], .enhanced, false, (4)⟩
def root_4_53_1855_right : MixedState := ⟨4, 52, 1721, 130, [⟨.reverseMulti 4, 1⟩], .tangent, true, (101)⟩
theorem root_4_53_1855_checked : root_4_53_1855_step.check root_4_53_1855_key = some (root_4_53_1855_left, root_4_53_1855_right) := by decide +kernel

def root_4_53_1855_left_split : InternalStep := ⟨0, 365, (0)⟩
def root_4_53_1855_left_child : MixedState := ⟨53, 2, 0, 495, [], .cone, false, (0)⟩
def root_4_53_1855_left_system : RightSystem := ⟨26235, [(130, 157), (0, 53), (1356, 4), (1, 40)], 365, (4)⟩
theorem root_4_53_1855_left_rect : root_4_53_1855_left_system.rect = false := by decide +kernel
theorem root_4_53_1855_left_split_rejected : root_4_53_1855_left_split.check root_4_53_1855_left = none := by decide +kernel

def root_4_53_1855_right_split : InternalStep := ⟨1599, 129, (0)⟩
def root_4_53_1855_right_child : MixedState := ⟨4, 51, 1599, 251, [⟨.reverseMulti 4, 1⟩], .cone, true, (0)⟩
def root_4_53_1855_right_system : RightSystem := ⟨26235, [(122, 157), (1599, 4), (1, 53), (1, 604)], 129, (101)⟩
theorem root_4_53_1855_right_rect : root_4_53_1855_right_system.rect = false := by decide +kernel
theorem root_4_53_1855_right_split_rejected : root_4_53_1855_right_split.check root_4_53_1855_right = none := by decide +kernel

def root_4_184_68392_key : RootKey := ⟨4, 184, 68392⟩
def root_4_184_68392_step : RootStep := ⟨true, 1455, 66937, [⟨.reverseMulti 3, 1⟩, ⟨.reverseMulti 6, 1⟩], (-10), (-1)⟩
def root_4_184_68392_left : MixedState := ⟨184, 3, 1455, 66928, [⟨.reverseMulti 3, 1⟩, ⟨.reverseMulti 6, 1⟩], .enhanced, false, (-10)⟩
def root_4_184_68392_right : MixedState := ⟨4, 183, 66928, 1455, [⟨.reverseMulti 3, 1⟩, ⟨.reverseMulti 6, 1⟩], .tangent, true, (-1)⟩
theorem root_4_184_68392_checked : root_4_184_68392_step.check root_4_184_68392_key = some (root_4_184_68392_left, root_4_184_68392_right) := by decide +kernel

def root_4_184_68392_left_split : InternalStep := ⟨0, 4280, (0)⟩
def root_4_184_68392_left_child : MixedState := ⟨184, 2, 0, 5735, [], .cone, false, (0)⟩
def root_4_184_68392_left_system : RightSystem := ⟨1055240, [(1455, 550), (0, 184), (62648, 4), (1, 24), (1, 84)], 4280, (-10)⟩
theorem root_4_184_68392_left_rect : root_4_184_68392_left_system.rect = false := by decide +kernel
theorem root_4_184_68392_left_split_rejected : root_4_184_68392_left_split.check root_4_184_68392_left = none := by decide +kernel

def root_4_184_68392_right_split : InternalStep := ⟨65514, 1405, (0)⟩
def root_4_184_68392_right_child : MixedState := ⟨4, 182, 65514, 2819, [⟨.reverseMulti 3, 1⟩, ⟨.reverseMulti 6, 1⟩], .cone, true, (0)⟩
def root_4_184_68392_right_system : RightSystem := ⟨1055240, [(1414, 550), (65514, 4), (50, 184), (1, 1638), (1, 3240)], 1405, (-1)⟩
theorem root_4_184_68392_right_rect : root_4_184_68392_right_system.rect = false := by decide +kernel
theorem root_4_184_68392_right_split_rejected : root_4_184_68392_right_split.check root_4_184_68392_right = none := by decide +kernel

def root_4_219_114357_key : RootKey := ⟨4, 219, 114357⟩
def root_4_219_114357_step : RootStep := ⟨true, 2051, 112306, [⟨.reverseMulti 10, 1⟩], (22), (162)⟩
def root_4_219_114357_left : MixedState := ⟨219, 3, 2051, 112296, [⟨.reverseMulti 10, 1⟩], .enhanced, false, (22)⟩
def root_4_219_114357_right : MixedState := ⟨4, 218, 112296, 2051, [⟨.reverseMulti 10, 1⟩], .tangent, true, (162)⟩
theorem root_4_219_114357_checked : root_4_219_114357_step.check root_4_219_114357_key = some (root_4_219_114357_left, root_4_219_114357_right) := by decide +kernel

def root_4_219_114357_left_split : InternalStep := ⟨1, 5907, (0)⟩
def root_4_219_114357_left_child : MixedState := ⟨219, 2, 1, 7957, [], .cone, false, (0)⟩
def root_4_219_114357_left_system : RightSystem := ⟨1774630, [(2050, 655), (1, 219), (106389, 4), (1, 220)], 5907, (22)⟩
theorem root_4_219_114357_left_rect : root_4_219_114357_left_system.rect = true := by decide +kernel
theorem root_4_219_114357_left_split_checked : root_4_219_114357_left_split.check root_4_219_114357_left = some (root_4_219_114357_left_child, root_4_219_114357_left_system) := by decide +kernel

def root_4_219_114357_right_split : InternalStep := ⟨110417, 1620, (0)⟩
def root_4_219_114357_right_child : MixedState := ⟨4, 217, 110417, 3499, [⟨.reverseMulti 10, 1⟩], .cone, true, (0)⟩
def root_4_219_114357_right_system : RightSystem := ⟨1774630, [(1879, 655), (110417, 4), (431, 219), (1, 6370)], 1620, (162)⟩
theorem root_4_219_114357_right_rect : root_4_219_114357_right_system.rect = false := by decide +kernel
theorem root_4_219_114357_right_split_rejected : root_4_219_114357_right_split.check root_4_219_114357_right = none := by decide +kernel

def root_4_332_392499_key : RootKey := ⟨4, 332, 392499⟩
def root_4_332_392499_step : RootStep := ⟨false, 387826, 4673, [⟨.multi 7, 1⟩, ⟨.multi 13, 1⟩], (-3), (-6)⟩
def root_4_332_392499_left : MixedState := ⟨4, 331, 387826, 4653, [⟨.multi 7, 1⟩, ⟨.multi 13, 1⟩], .enhanced, false, (-3)⟩
def root_4_332_392499_right : MixedState := ⟨332, 3, 4653, 387826, [⟨.multi 7, 1⟩, ⟨.multi 13, 1⟩], .tangent, true, (-6)⟩
theorem root_4_332_392499_checked : root_4_332_392499_step.check root_4_332_392499_key = some (root_4_332_392499_left, root_4_332_392499_right) := by decide +kernel

def root_4_332_392499_left_split : InternalStep := ⟨383298, 4325, (0)⟩
def root_4_332_392499_left_child : MixedState := ⟨4, 330, 383298, 8853, [], .cone, false, (0)⟩
def root_4_332_392499_left_system : RightSystem := ⟨6154284, [(4528, 994), (383298, 4), (328, 332), (1, 2408), (1, 4628)], 4325, (-3)⟩
theorem root_4_332_392499_left_rect : root_4_332_392499_left_system.rect = false := by decide +kernel
theorem root_4_332_392499_left_split_rejected : root_4_332_392499_left_split.check root_4_332_392499_left = none := by decide +kernel

def root_4_332_392499_right_split : InternalStep := ⟨0, 13864, (0)⟩
def root_4_332_392499_right_child : MixedState := ⟨332, 2, 0, 18517, [⟨.multi 7, 1⟩, ⟨.multi 13, 1⟩], .cone, true, (0)⟩
def root_4_332_392499_right_system : RightSystem := ⟨6154284, [(4653, 994), (0, 332), (373962, 4), (1, 6874), (1, 12610)], 13864, (-6)⟩
theorem root_4_332_392499_right_rect : root_4_332_392499_right_system.rect = false := by decide +kernel
theorem root_4_332_392499_right_split_rejected : root_4_332_392499_right_split.check root_4_332_392499_right = none := by decide +kernel

def root_4_386_614352_key : RootKey := ⟨4, 386, 614352⟩
def root_4_386_614352_step : RootStep := ⟨false, 608050, 6302, [⟨.multi 22, 1⟩], (45), (180)⟩
def root_4_386_614352_left : MixedState := ⟨4, 385, 608050, 6280, [⟨.multi 22, 1⟩], .enhanced, false, (45)⟩
def root_4_386_614352_right : MixedState := ⟨386, 3, 6280, 608050, [⟨.multi 22, 1⟩], .tangent, true, (180)⟩
theorem root_4_386_614352_checked : root_4_386_614352_step.check root_4_386_614352_key = some (root_4_386_614352_left, root_4_386_614352_right) := by decide +kernel

def root_4_386_614352_left_split : InternalStep := ⟨602140, 5231, (0)⟩
def root_4_386_614352_left_child : MixedState := ⟨4, 384, 602140, 11141, [], .cone, false, (0)⟩
def root_4_386_614352_left_system : RightSystem := ⟨9660036, [(5910, 1156), (602140, 4), (1049, 386), (1, 9416)], 5231, (45)⟩
theorem root_4_386_614352_left_rect : root_4_386_614352_left_system.rect = false := by decide +kernel
theorem root_4_386_614352_left_split_rejected : root_4_386_614352_left_split.check root_4_386_614352_left = none := by decide +kernel

def root_4_386_614352_right_split : InternalStep := ⟨0, 18724, (0)⟩
def root_4_386_614352_right_child : MixedState := ⟨386, 2, 0, 25004, [⟨.multi 22, 1⟩], .cone, true, (0)⟩
def root_4_386_614352_right_system : RightSystem := ⟨9660036, [(6280, 1156), (0, 386), (589326, 4), (1, 24508)], 18724, (180)⟩
theorem root_4_386_614352_right_rect : root_4_386_614352_right_system.rect = false := by decide +kernel
theorem root_4_386_614352_right_split_rejected : root_4_386_614352_right_split.check root_4_386_614352_right = none := by decide +kernel

def root_5_41_6654_key : RootKey := ⟨5, 41, 6654⟩
def root_5_41_6654_step : RootStep := ⟨false, 5930, 724, [⟨.multi 9, 1⟩], (-1), (-29)⟩
def root_5_41_6654_left : MixedState := ⟨5, 40, 5930, 715, [⟨.multi 9, 1⟩], .enhanced, false, (-1)⟩
def root_5_41_6654_right : MixedState := ⟨41, 4, 715, 5930, [⟨.multi 9, 1⟩], .tangent, true, (-29)⟩
theorem root_5_41_6654_checked : root_5_41_6654_step.check root_5_41_6654_key = some (root_5_41_6654_left, root_5_41_6654_right) := by decide +kernel

def root_5_41_6654_left_split : InternalStep := ⟨5258, 714, (0)⟩
def root_5_41_6654_left_child : MixedState := ⟨5, 39, 5258, 1386, [], .cone, false, (0)⟩
def root_5_41_6654_left_system : RightSystem := ⟨135751, [(672, 161), (5258, 5), (1, 41), (1, 513)], 714, (-1)⟩
theorem root_5_41_6654_left_rect : root_5_41_6654_left_system.rect = false := by decide +kernel
theorem root_5_41_6654_left_split_rejected : root_5_41_6654_left_split.check root_5_41_6654_left = none := by decide +kernel

def root_5_41_6654_right_split : InternalStep := ⟨0, 2587, (0)⟩
def root_5_41_6654_right_child : MixedState := ⟨41, 3, 0, 3302, [⟨.multi 9, 1⟩], .cone, true, (0)⟩
def root_5_41_6654_right_system : RightSystem := ⟨135751, [(715, 161), (0, 41), (3343, 5), (1, 1305)], 2587, (-29)⟩
theorem root_5_41_6654_right_rect : root_5_41_6654_right_system.rect = false := by decide +kernel
theorem root_5_41_6654_right_split_rejected : root_5_41_6654_right_split.check root_5_41_6654_right = none := by decide +kernel

def root_5_57_22626_key : RootKey := ⟨5, 57, 22626⟩
def root_5_57_22626_step : RootStep := ⟨false, 20801, 1825, [⟨.multi 6, 1⟩], (19), (15)⟩
def root_5_57_22626_left : MixedState := ⟨5, 56, 20801, 1819, [⟨.multi 6, 1⟩], .enhanced, false, (19)⟩
def root_5_57_22626_right : MixedState := ⟨57, 4, 1819, 20801, [⟨.multi 6, 1⟩], .tangent, true, (15)⟩
theorem root_5_57_22626_checked : root_5_57_22626_step.check root_5_57_22626_key = some (root_5_57_22626_left, root_5_57_22626_right) := by decide +kernel

def root_5_57_22626_left_split : InternalStep := ⟨19068, 1816, (0)⟩
def root_5_57_22626_left_child : MixedState := ⟨5, 55, 19068, 3549, [], .cone, false, (0)⟩
def root_5_57_22626_left_system : RightSystem := ⟨487635, [(1733, 225), (19068, 5), (3, 57), (1, 402)], 1816, (19)⟩
theorem root_5_57_22626_left_rect : root_5_57_22626_left_system.rect = true := by decide +kernel
theorem root_5_57_22626_left_split_checked : root_5_57_22626_left_split.check root_5_57_22626_left = some (root_5_57_22626_left_child, root_5_57_22626_left_system) := by decide +kernel

def root_5_57_22626_right_split : InternalStep := ⟨1, 6688, (0)⟩
def root_5_57_22626_right_child : MixedState := ⟨57, 3, 1, 8506, [⟨.multi 6, 1⟩], .cone, true, (0)⟩
def root_5_57_22626_right_system : RightSystem := ⟨487635, [(1818, 225), (1, 57), (14113, 5), (1, 1290)], 6688, (15)⟩
theorem root_5_57_22626_right_rect : root_5_57_22626_right_system.rect = false := by decide +kernel
theorem root_5_57_22626_right_split_rejected : root_5_57_22626_right_split.check root_5_57_22626_right = none := by decide +kernel


theorem root_4_39_786_left_core : root_4_39_786_left_split.checkCore root_4_39_786_left = some (root_4_39_786_left_child, root_4_39_786_left_system) :=
  by decide +kernel

theorem root_4_39_786_right_core : root_4_39_786_right_split.checkCore root_4_39_786_right = some (root_4_39_786_right_child, root_4_39_786_right_system) :=
  by decide +kernel

theorem root_4_40_843_left_core : root_4_40_843_left_split.checkCore root_4_40_843_left = some (root_4_40_843_left_child, root_4_40_843_left_system) :=
  by decide +kernel

theorem root_4_40_843_right_core : root_4_40_843_right_split.checkCore root_4_40_843_right = some (root_4_40_843_right_child, root_4_40_843_right_system) :=
  by decide +kernel

theorem root_4_43_1031_left_core : root_4_43_1031_left_split.checkCore root_4_43_1031_left = some (root_4_43_1031_left_child, root_4_43_1031_left_system) :=
  by decide +kernel

theorem root_4_43_1031_right_core : root_4_43_1031_right_split.checkCore root_4_43_1031_right = some (root_4_43_1031_right_child, root_4_43_1031_right_system) :=
  by decide +kernel

theorem root_4_53_1855_left_core : root_4_53_1855_left_split.checkCore root_4_53_1855_left = some (root_4_53_1855_left_child, root_4_53_1855_left_system) :=
  by decide +kernel

theorem root_4_53_1855_right_core : root_4_53_1855_right_split.checkCore root_4_53_1855_right = some (root_4_53_1855_right_child, root_4_53_1855_right_system) :=
  by decide +kernel

theorem root_4_184_68392_left_core : root_4_184_68392_left_split.checkCore root_4_184_68392_left = some (root_4_184_68392_left_child, root_4_184_68392_left_system) :=
  by decide +kernel

theorem root_4_184_68392_right_core : root_4_184_68392_right_split.checkCore root_4_184_68392_right = some (root_4_184_68392_right_child, root_4_184_68392_right_system) :=
  by decide +kernel

theorem root_4_219_114357_left_core : root_4_219_114357_left_split.checkCore root_4_219_114357_left = some (root_4_219_114357_left_child, root_4_219_114357_left_system) :=
  by decide +kernel

theorem root_4_219_114357_right_core : root_4_219_114357_right_split.checkCore root_4_219_114357_right = some (root_4_219_114357_right_child, root_4_219_114357_right_system) :=
  by decide +kernel

theorem root_4_332_392499_left_core : root_4_332_392499_left_split.checkCore root_4_332_392499_left = some (root_4_332_392499_left_child, root_4_332_392499_left_system) :=
  by decide +kernel

theorem root_4_332_392499_right_core : root_4_332_392499_right_split.checkCore root_4_332_392499_right = some (root_4_332_392499_right_child, root_4_332_392499_right_system) :=
  by decide +kernel

theorem root_4_386_614352_left_core : root_4_386_614352_left_split.checkCore root_4_386_614352_left = some (root_4_386_614352_left_child, root_4_386_614352_left_system) :=
  by decide +kernel

theorem root_4_386_614352_right_core : root_4_386_614352_right_split.checkCore root_4_386_614352_right = some (root_4_386_614352_right_child, root_4_386_614352_right_system) :=
  by decide +kernel

theorem root_5_41_6654_left_core : root_5_41_6654_left_split.checkCore root_5_41_6654_left = some (root_5_41_6654_left_child, root_5_41_6654_left_system) :=
  by decide +kernel

theorem root_5_41_6654_right_core : root_5_41_6654_right_split.checkCore root_5_41_6654_right = some (root_5_41_6654_right_child, root_5_41_6654_right_system) :=
  by decide +kernel

theorem root_5_57_22626_left_core : root_5_57_22626_left_split.checkCore root_5_57_22626_left = some (root_5_57_22626_left_child, root_5_57_22626_left_system) :=
  by decide +kernel

theorem root_5_57_22626_right_core : root_5_57_22626_right_split.checkCore root_5_57_22626_right = some (root_5_57_22626_right_child, root_5_57_22626_right_system) :=
  by decide +kernel

end
end BDD.GeneralDegree.Multiway.Pilots
