module

public import BDdGLeanFormalization.GeneralDegree.Replay
import Mathlib.Tactic
import all Mathlib.Data.List.Sort

namespace BDD.GeneralDegree.Multiway.Pilots
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def groupedBatch00 : List (MixedState × List ℕ) := [
  (⟨40, 2, 0, 282, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨40, 2, 0, 282, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨41, 2, 0, 292, [⟨.four, 1⟩, ⟨.multi 7, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨42, 2, 1, 281, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨43, 2, 0, 322, [⟨.four, 2⟩, ⟨.multi 4, 1⟩], .cone, true, (0)⟩, [2, 0]),
  (⟨44, 2, 0, 339, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨44, 2, 0, 337, [⟨.four, 1⟩, ⟨.multi 6, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨46, 2, 0, 371, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨47, 2, 0, 387, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨47, 2, 0, 387, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨48, 2, 1, 368, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨49, 2, 0, 422, [⟨.multi 3, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨50, 2, 0, 435, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨50, 2, 0, 434, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨52, 2, 0, 470, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨54, 2, 1, 472, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch00_checked : groupedBatch00.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch01 : List (MixedState × List ℕ) := [
  (⟨54, 2, 1, 474, [⟨.multi 3, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨55, 2, 0, 526, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨56, 2, 0, 544, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨56, 2, 0, 542, [⟨.four, 1⟩, ⟨.multi 7, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨57, 2, 1, 526, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨58, 2, 0, 582, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨59, 2, 0, 603, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨59, 2, 0, 602, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨60, 2, 1, 585, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨60, 2, 1, 583, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨61, 2, 0, 646, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨63, 2, 1, 647, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨63, 2, 1, 643, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨64, 2, 0, 708, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨66, 2, 1, 707, [⟨.multi 3, 1⟩, ⟨.multi 5, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨67, 2, 0, 770, [⟨.four, 1⟩, ⟨.multi 3, 1⟩, ⟨.multi 7, 1⟩], .cone, true, (0)⟩, [1, 1, 0])
]
theorem groupedBatch01_checked : groupedBatch01.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch02 : List (MixedState × List ℕ) := [
  (⟨70, 2, 0, 845, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨71, 2, 0, 870, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨72, 2, 1, 845, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨72, 2, 1, 844, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨74, 2, 0, 942, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨76, 2, 0, 997, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨77, 2, 0, 1023, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨77, 2, 0, 1022, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨78, 2, 1, 991, [⟨.multi 3, 1⟩, ⟨.multi 7, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨78, 2, 1, 996, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨79, 2, 0, 1071, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨80, 2, 0, 1097, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨82, 2, 0, 1156, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨85, 2, 0, 1241, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨87, 2, 1, 1239, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨87, 2, 1, 1242, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch02_checked : groupedBatch02.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch03 : List (MixedState × List ℕ) := [
  (⟨88, 2, 0, 1330, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨91, 2, 0, 1412, [⟨.multi 4, 1⟩, ⟨.multi 10, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨92, 2, 0, 1449, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨96, 2, 1, 1498, [⟨.multi 3, 1⟩, ⟨.multi 4, 1⟩, ⟨.multi 15, 1⟩], .cone, true, (0)⟩, [1, 1, 0]),
  (⟨97, 2, 0, 1610, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨99, 2, 1, 1612, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨101, 2, 0, 1743, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨101, 2, 0, 1747, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨102, 2, 1, 1707, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨103, 2, 0, 1815, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨105, 2, 1, 1816, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨108, 2, 1, 1918, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨109, 2, 0, 2026, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨110, 2, 0, 2067, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨110, 2, 0, 2068, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨111, 2, 1, 2030, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch03_checked : groupedBatch03.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch04 : List (MixedState × List ℕ) := [
  (⟨112, 2, 0, 2142, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨113, 2, 0, 2178, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨114, 2, 1, 2137, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨117, 2, 1, 2259, [⟨.multi 3, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨118, 2, 0, 2374, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨123, 2, 1, 2492, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨125, 2, 0, 2658, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨127, 2, 0, 2748, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨128, 2, 0, 2787, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨130, 2, 0, 2874, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨131, 2, 0, 2919, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨133, 2, 0, 3006, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨134, 2, 0, 3051, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨138, 2, 1, 3147, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨139, 2, 0, 3282, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨140, 2, 0, 3329, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch04_checked : groupedBatch04.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch05 : List (MixedState × List ℕ) := [
  (⟨143, 2, 0, 3471, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨144, 2, 1, 3426, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨145, 2, 0, 3571, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨146, 2, 0, 3616, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨148, 2, 0, 3715, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨152, 2, 0, 3918, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨153, 2, 1, 3865, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨154, 2, 0, 4022, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨156, 2, 1, 4019, [⟨.four, 2⟩, ⟨.multi 7, 1⟩], .cone, true, (0)⟩, [2, 0]),
  (⟨158, 2, 0, 4225, [⟨.multi 3, 1⟩, ⟨.multi 12, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨159, 2, 1, 4181, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨163, 2, 0, 4498, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨164, 2, 0, 4550, [⟨.four, 1⟩, ⟨.multi 13, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨167, 2, 0, 4723, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨168, 2, 1, 4667, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨173, 2, 0, 5069, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch05_checked : groupedBatch05.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch06 : List (MixedState × List ℕ) := [
  (⟨175, 2, 0, 5179, [⟨.multi 13, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨176, 2, 0, 5246, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨180, 2, 1, 5358, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨181, 2, 0, 5543, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨183, 2, 1, 5540, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨186, 2, 1, 5723, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨192, 2, 1, 6109, [⟨.multi 3, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨193, 2, 0, 6293, [⟨.four, 1⟩, ⟨.multi 10, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨195, 2, 1, 6296, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨197, 2, 0, 6556, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨199, 2, 0, 6691, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨200, 2, 0, 6764, [⟨.multi 3, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨201, 2, 1, 6695, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨202, 2, 0, 6898, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨203, 2, 0, 6962, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨205, 2, 0, 7092, [⟨.multi 3, 1⟩, ⟨.multi 12, 1⟩], .cone, true, (0)⟩, [1, 0])
]
theorem groupedBatch06_checked : groupedBatch06.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch07 : List (MixedState × List ℕ) := [
  (⟨207, 2, 1, 7099, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨208, 2, 0, 7309, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨209, 2, 0, 7374, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨212, 2, 0, 7589, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨213, 2, 1, 7519, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨214, 2, 0, 7732, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨218, 2, 0, 8021, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨220, 2, 0, 8167, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨222, 2, 1, 8170, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨223, 2, 0, 8391, [⟨.four, 1⟩, ⟨.multi 7, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨226, 2, 0, 8617, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨227, 2, 0, 8693, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨228, 2, 1, 8617, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨229, 2, 0, 8842, [⟨.multi 13, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨232, 2, 0, 9075, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨235, 2, 0, 9312, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch07_checked : groupedBatch07.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch08 : List (MixedState × List ℕ) := [
  (⟨237, 2, 1, 9317, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨239, 2, 0, 9629, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨241, 2, 0, 9791, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨245, 2, 0, 10114, [⟨.multi 13, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨246, 2, 1, 10036, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨249, 2, 1, 10277, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨252, 2, 1, 10532, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨253, 2, 0, 10783, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨254, 2, 0, 10876, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨258, 2, 1, 11039, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨259, 2, 0, 11295, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨260, 2, 0, 11390, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨262, 2, 0, 11557, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨263, 2, 0, 11647, [⟨.multi 13, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨267, 2, 1, 11833, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨268, 2, 0, 12094, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch08_checked : groupedBatch08.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch09 : List (MixedState × List ℕ) := [
  (⟨269, 2, 0, 12187, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨270, 2, 1, 12091, [⟨.multi 14, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨274, 2, 0, 12636, [⟨.multi 14, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨276, 2, 1, 12645, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨277, 2, 0, 12917, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨278, 2, 0, 13012, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨279, 2, 1, 12913, [⟨.multi 14, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨280, 2, 0, 13195, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨284, 2, 0, 13569, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨289, 2, 0, 14052, [⟨.multi 13, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨290, 2, 0, 14159, [⟨.multi 3, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨291, 2, 1, 14053, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨293, 2, 0, 14441, [⟨.multi 14, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨295, 2, 0, 14640, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨296, 2, 0, 14747, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨297, 2, 1, 14646, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch09_checked : groupedBatch09.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch10 : List (MixedState × List ℕ) := [
  (⟨298, 2, 0, 14945, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨299, 2, 0, 15038, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨300, 2, 1, 14934, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨301, 2, 0, 15236, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨302, 2, 0, 15345, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨303, 2, 1, 15239, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨304, 2, 0, 15547, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨305, 2, 0, 15643, [⟨.multi 14, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨307, 2, 0, 15859, [⟨.multi 3, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨309, 2, 1, 15852, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨312, 2, 1, 16155, [⟨.multi 17, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨315, 2, 1, 16468, [⟨.multi 17, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨316, 2, 0, 16793, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨317, 2, 0, 16890, [⟨.multi 17, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨319, 2, 0, 17111, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨320, 2, 0, 17215, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch10_checked : groupedBatch10.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch11 : List (MixedState × List ℕ) := [
  (⟨322, 2, 0, 17429, [⟨.multi 13, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨323, 2, 0, 17540, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨325, 2, 0, 17751, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨326, 2, 0, 17862, [⟨.multi 14, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨328, 2, 0, 18085, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨330, 2, 1, 18090, [⟨.multi 5, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨331, 2, 0, 18414, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨332, 2, 0, 18517, [⟨.multi 7, 1⟩, ⟨.multi 13, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨333, 2, 1, 18417, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨335, 2, 0, 18859, [⟨.multi 13, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨336, 2, 1, 18752, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨337, 2, 0, 19084, [⟨.multi 13, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨338, 2, 0, 19194, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨340, 2, 0, 19420, [⟨.multi 17, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨341, 2, 0, 19535, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨344, 2, 0, 19879, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch11_checked : groupedBatch11.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch12 : List (MixedState × List ℕ) := [
  (⟨345, 2, 1, 19762, [⟨.multi 18, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨346, 2, 0, 20111, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨348, 2, 1, 20114, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨349, 2, 0, 20459, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨350, 2, 0, 20574, [⟨.multi 18, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨355, 2, 0, 21165, [⟨.multi 17, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨356, 2, 0, 21282, [⟨.multi 19, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨357, 2, 1, 21175, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨359, 2, 0, 21644, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨360, 2, 1, 21525, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨363, 2, 1, 21893, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨365, 2, 0, 22378, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨366, 2, 1, 22258, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨367, 2, 0, 22612, [⟨.multi 20, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨368, 2, 0, 22743, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨371, 2, 0, 23118, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch12_checked : groupedBatch12.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch13 : List (MixedState × List ℕ) := [
  (⟨372, 2, 1, 22985, [⟨.multi 17, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨373, 2, 0, 23364, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨375, 2, 1, 23359, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨378, 2, 1, 23733, [⟨.multi 18, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨381, 2, 1, 24126, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨382, 2, 0, 24508, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨383, 2, 0, 24634, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨384, 2, 1, 24501, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨385, 2, 0, 24882, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨386, 2, 0, 25004, [⟨.multi 22, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨387, 2, 1, 24881, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨388, 2, 0, 25277, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨389, 2, 0, 25400, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨390, 2, 1, 25274, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨391, 2, 0, 25660, [⟨.multi 16, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨392, 2, 0, 25803, [⟨.multi 4, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch13_checked : groupedBatch13.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch14 : List (MixedState × List ℕ) := [
  (⟨393, 2, 1, 25669, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨394, 2, 0, 26064, [⟨.multi 6, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨395, 2, 0, 26187, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨397, 2, 0, 26450, [⟨.multi 17, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨399, 2, 1, 26452, [⟨.multi 15, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨401, 2, 0, 26981, [⟨.multi 3, 1⟩, ⟨.multi 17, 1⟩], .cone, true, (0)⟩, [1, 0]),
  (⟨402, 2, 1, 26860, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨403, 2, 0, 27267, [⟨.multi 3, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨404, 2, 0, 27395, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨405, 2, 1, 27258, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨406, 2, 0, 27665, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨410, 2, 0, 28210, [⟨.multi 12, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨411, 2, 1, 28064, [⟨.multi 21, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨414, 2, 1, 28483, [⟨.multi 14, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨415, 2, 0, 28902, [⟨.multi 10, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨416, 2, 0, 29042, [⟨.multi 9, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch14_checked : groupedBatch14.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatch15 : List (MixedState × List ℕ) := [
  (⟨417, 2, 1, 28904, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨418, 2, 0, 29316, [⟨.multi 14, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨419, 2, 0, 29459, [⟨.multi 11, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨421, 2, 0, 29731, [⟨.multi 20, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨422, 2, 0, 29884, [⟨.multi 8, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨429, 2, 1, 30589, [⟨.multi 13, 1⟩], .cone, true, (0)⟩, [0]),
  (⟨432, 2, 1, 31025, [⟨.multi 7, 1⟩], .cone, true, (0)⟩, [0])
]
theorem groupedBatch15_checked : groupedBatch15.all (fun x => Terminal.check x.1 (.groupedSquare x.2)) = true := by decide +kernel

def groupedBatches : List (List (MixedState × List ℕ)) := [groupedBatch00, groupedBatch01, groupedBatch02, groupedBatch03, groupedBatch04, groupedBatch05, groupedBatch06, groupedBatch07, groupedBatch08, groupedBatch09, groupedBatch10, groupedBatch11, groupedBatch12, groupedBatch13, groupedBatch14, groupedBatch15]
def allGrouped : List (MixedState × List ℕ) := groupedBatches.flatten
theorem grouped_count : allGrouped.length = 247 := by decide +kernel

def grouped36Mixed : MixedState := ⟨36, 2, 1, 194, [⟨.four, 1⟩, ⟨.multi 3, 1⟩, ⟨.five, 1⟩, ⟨.multi 4, 1⟩, ⟨.two, 1⟩], .cone, true, (0)⟩
def grouped36Allocation : List ℕ := [1, 1, 1, 0, 0]
theorem grouped36_checked : Terminal.check grouped36Mixed (.groupedSquare grouped36Allocation) = true := by decide +kernel
theorem grouped36_badAllocation : Terminal.check grouped36Mixed (.groupedSquare [1,2,1,0,0]) = false := by decide +kernel

end
end BDD.GeneralDegree.Multiway.Pilots
