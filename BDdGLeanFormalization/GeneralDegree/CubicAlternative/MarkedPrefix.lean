module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.CubicSeparated
public import BDdGLeanFormalization.GeneralDegree.Multiway.Extensions
public import BDdGLeanFormalization.GeneralDegree.Multiway.Complement
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer

@[expose] public section

noncomputable def markedTangentPlanes (K : Type*) [Field K] {s : ℕ} (hs : 1 ≤ s) :=
  ((forwardTuple K hs).common 1).planes

/-- Exact rank of the actual common-line tangent group in the split support. -/
theorem markedTangent_rank (K : Type*) [Field K] {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    finrank K (cubicGroup (H := Fin m → K) (markedTangentPlanes K hs)) =
      s*(3*(s*2+1+m)-8)-loss s := by
  let E := ((forwardTuple K hs).common 1).withComplement m
  have h := E.tangent
  change finrank K ↥(⨆ i, wedgePiece (E.planes i) 2)+loss s =
    s*(3*((s*2-2)+m)+1) at h
  have he : (⨆ i, wedgePiece (E.planes i) 2) =
      cubicGroup (H := Fin m → K) (markedTangentPlanes K hs) := by
    dsimp only [cubicGroup]
    exact iSup_congr fun i => congrArg (fun U => wedgePiece U 2)
      (((forwardTuple K hs).common 1).withComplement_planes m i)
  rw [he,show 3*(s*2-2+m)+1 = 3*(s*2+1+m)-8 by omega] at h
  exact Nat.eq_sub_of_add_eq h

/-- Extend an actual separated one-group prefix by its ordinary cofactor
slots using the known fixed-background stationarity theorem. -/
theorem one_marked_tangent_prefix_of_computations {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK)
    {s m a c b : ℕ} (hs : 1 ≤ s) (hm : 10 ≤ m)
    (hproxy : (a+c)*(3*m-8) ≤ m.choose 3)
    (cut : s*(3*(s*2+1+m)-8)-loss s +
      ordinaryCubicNominal (s*2+1+m) a c 0 + (b-1)*4 + (3*(s*2+1+m)-8)*3 <
        (s*2+1+m).choose 3) :
    CubicMixedRank (cubicGroup (H := Fin m → K) (markedTangentPlanes K hs)) a c b
      (s*(3*(s*2+1+m)-8)-loss s + ordinaryCubicNominal (s*2+1+m) a c b) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let H := Fin m → K
  let B := Coordinates K (Ax s → K) 1
  let Q : Submodule K (⋀[K]^3 (B×H)) := cubicGroup (markedTangentPlanes K hs)
  let n := s*2+1+m
  let d := s*(3*n-8)-loss s
  have hd : finrank K H = m := by simp [H]
  have hb : finrank K B = s*2+1 := by
    have hh := ((forwardTuple K hs).common 1).ambient
    change finrank K B = _ at hh
    rw [hh]
    omega
  have hn : finrank K (B×H) = n := by rw [Module.finrank_prod,hb,hd]
  have hgood : 6 ≤ finrank K (B×H) := by rw [hn]; dsimp [n]; omega
  have hQ : finrank K Q = d := markedTangent_rank K hs m
  have hr := ordinary_cubic_prefix_of_computations (K := K) (b := 0) hc hm hproxy (Or.inl rfl)
  have hr' := cubic_separated_prefix (markedTangentPlanes K hs) (H := H) (by omega : 6 ≤ finrank K H)
    (by rw [hd]; exact hr) (d := d) hQ.ge
  have hQt : Q ≠ ⊤ := by
    intro h
    have he : d = n.choose 3 := by
      rw [← hQ,h,finrank_top,exteriorPower.finrank_eq,hn]
    have hh := cut
    change d + ordinaryCubicNominal n a c 0 + (b-1)*4 + (3*n-8)*3 < n.choose 3 at hh
    omega
  have hfinal := cubic_fixed_background_extension Q (stable_group_cubic _) hQt hgood
    (by omega : 4 ≤ finrank K H) hr'
    (b := b) (Or.inr (by rw [hn]; exact cut))
  have he : d+ordinaryCubicNominal n a c b =
      d+ordinaryCubicNominal n a c 0+4*b := by simp [ordinaryCubicNominal,add_assoc]
  rw [hn,← he] at hfinal
  exact hfinal

end
end BDD.GeneralDegree.CubicAlternative
