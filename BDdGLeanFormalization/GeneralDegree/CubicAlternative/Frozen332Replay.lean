module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.TangentReplayModel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ForwardReplayModel
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.MarkedPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.OrdinaryAnnotated
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SeededOrdinaryPlans
import Mathlib.Tactic
import all Mathlib.Data.List.Sort
import all BDdGLeanFormalization.GeneralDegree.Replay

/-! The two-group frozen-prefix pilot through both actual signed branches. -/

namespace BDD.GeneralDegree.CubicAlternative
@[expose] public section
open Module ExteriorSquare

private def sizes : Bool → ℕ
  | false => 7
  | true => 13

/-- Historical frozen-prefix plan 0 for key (4,332,392499), left path, index 0.
The two actual enhanced radial groups retain independent whole-slot orbits. -/
private theorem frozen_4_332_392499_left {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicOrbitRank (fun j : Bool =>
      forwardCubicSpace (K := K) (H := Fin 334 → K) (s := sizes j)
        (by cases j <;> decide) (by rw [show finrank K (Fin 334 → K) = 334 by simp]; cases j <;> decide))
      4528 328 383298 6149956 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hr := forward_frozen_prefix_of_computations (K := K) hc
    (n := 334) (a := 4528) (c := 328) (b := 383298) (by decide)
    sizes (by decide) (by decide) (by decide)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
    (by rw [Nat.choose_eq_fast_choose]; decide +kernel)
  have he : (∑ j : Bool, (sizes j * (334-2) + BDD.GeneralDegree.Multiway.loss (sizes j))) +
      ordinaryCubicNominal 334 4528 328 383298 = 6149956 := by decide +kernel
  rwa [he] at hr


open BDD.GeneralDegree BDD.GeneralDegree.Multiway BDD.GeneralDegree.UnitTransfer
open exteriorPower exteriorPower.Hyperplane

private abbrev Support (K : Type*) (s : ℕ) := Coordinates K (Ax s → K) 1

private noncomputable def tangentPlanes (K : Type*) [Field K] (j : Bool) :
    Fin (sizes j) → Submodule K (Support K 7 × Support K 13) :=
  match j with
  | false => fun i => (markedTangentPlanes K (s := 7) (by decide) i).map
      (LinearMap.inl K (Support K 7) (Support K 13))
  | true => fun i => (markedTangentPlanes K (s := 13) (by decide) i).map
      (LinearMap.inr K (Support K 7) (Support K 13))

/-- The nonradial cubic rank of the companion historical right subsystem in
the split coordinates of the two common-line tangent groups and the residual space. -/
private theorem frozen_4_332_392499_right {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) :
    CubicOrbitRank (fun j => cubicGroup (H := Fin 292 → K) (tangentPlanes K j))
      4653 0 373962 6140414 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let L := Support K 7
  let R := Support K 13
  let H := Fin 292 → K
  let B := L × R
  let eL := finBasis K L
  let eR := finBasis K R
  let index := Fin (finrank K L) ⊕ Fin (finrank K R)
  let support : Bool → Set index
    | false => Set.range Sum.inl
    | true => Set.range Sum.inr
  have hd : Pairwise fun i j => Disjoint (support i) (support j) := by
    intro i j h
    cases i <;> cases j
    · contradiction
    · apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      have bad := hu.trans hv.symm
      cases bad
    · apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      have bad := hu.trans hv.symm
      cases bad
    · contradiction
  have hL : finrank K L = 15 := by change finrank K ((Fin 14 → K) × K) = _; simp [Module.finrank_prod]
  have hR : finrank K R = 27 := by change finrank K ((Fin 26 → K) × K) = _; simp [Module.finrank_prod]
  have hH : finrank K H = 292 := by simp [H]
  have hB : finrank K (B × H) = 334 := by simp [B,Module.finrank_prod,hL,hR,hH]
  have hbL : coordinateSpan (eL.prod eR) (support false) = (LinearMap.inl K L R).range := by
    change coordinateSpan (eL.prod eR) (Set.range Sum.inl) = _
    rw [coordinateSpan,← Set.range_comp,← Submodule.map_top,← eL.span_eq,Submodule.map_span,
      ← Set.range_comp]
    congr 2
    funext j
    exact Basis.prod_apply eL eR (.inl j)
  have hbR : coordinateSpan (eL.prod eR) (support true) = (LinearMap.inr K L R).range := by
    change coordinateSpan (eL.prod eR) (Set.range Sum.inr) = _
    rw [coordinateSpan,← Set.range_comp,← Submodule.map_top,← eR.span_eq,Submodule.map_span,
      ← Set.range_comp]
    congr 2
    funext j
    exact Basis.prod_apply eL eR (.inr j)
  have hcontain (j : Bool) (i : Fin (sizes j)) :
      tangentPlanes K j i ≤ coordinateSpan (eL.prod eR) (support j) := by
    cases j
    · rw [hbL]
      intro x hx
      obtain ⟨x,_,rfl⟩ := hx
      exact LinearMap.mem_range_self _ x
    · rw [hbR]
      intro x hx
      obtain ⟨x,_,rfl⟩ := hx
      exact LinearMap.mem_range_self _ x
  let Q (j : Bool) := cubicGroup (H := H) (tangentPlanes K j)
  have hQL : finrank K (Q false) = 6874 := by
    let e : (L × (Fin 319 → K)) ≃ₗ[K] (B × H) :=
      ((LinearEquiv.refl K L).prodCongr
        (LinearEquiv.ofFinrankEq (Fin 319 → K) (R × H) (by simp [Module.finrank_prod,hR,hH]))).trans
        (LinearEquiv.prodAssoc K L R H).symm
    have ecomp : e.toLinearMap.comp (LinearMap.inl K L (Fin 319 → K)) =
        (LinearMap.inl K B H).comp (LinearMap.inl K L R) := by
      apply LinearMap.ext
      intro x
      simp [e]
      rfl
    have he := map_cubicGroup_of_inclusions (markedTangentPlanes K (s := 7) (by decide))
      (LinearMap.inl K L R) e ecomp
    change _ = Q false at he
    rw [← he]
    change finrank K ↥((cubicGroup _).map (extEquiv 3 e).toLinearMap) = _
    rw [(extEquiv 3 e).finrank_map_eq]
    exact (markedTangent_rank K (s := 7) (by decide) 319).trans (by decide)
  have hQR : finrank K (Q true) = 12610 := by
    let e : (R × (Fin 307 → K)) ≃ₗ[K] (B × H) :=
      (((LinearEquiv.refl K R).prodCongr
        (LinearEquiv.ofFinrankEq (Fin 307 → K) (L × H) (by simp [Module.finrank_prod,hL,hH]))).trans
        (LinearEquiv.prodAssoc K R L H).symm).trans
        ((LinearEquiv.prodComm K R L).prodCongr (LinearEquiv.refl K H))
    have ecomp : e.toLinearMap.comp (LinearMap.inl K R (Fin 307 → K)) =
        (LinearMap.inl K B H).comp (LinearMap.inr K L R) := by
      apply LinearMap.ext
      intro x
      simp [e]
      exact ⟨rfl,rfl⟩
    have he := map_cubicGroup_of_inclusions (markedTangentPlanes K (s := 13) (by decide))
      (LinearMap.inr K L R) e ecomp
    change _ = Q true at he
    rw [← he]
    change finrank K ↥((cubicGroup _).map (extEquiv 3 e).toLinearMap) = _
    rw [(extEquiv 3 e).finrank_map_eq]
    exact (markedTangent_rank K (s := 13) (by decide) 307).trans (by decide)
  have hsum : (∑ j : Bool, finrank K (Q j)) = 19484 := by
    rw [Fintype.sum_bool,hQL,hQR]
  have hp : OrdinaryCubicIndependent K 292 4653 0 0 :=
    ordinary_cubic_prefix_of_computations hc (by decide)
      (by rw [Nat.choose_eq_fast_choose]; decide +kernel) (Or.inl rfl)
  have hp' : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) 4653 0 0
      (ordinaryCubicNominal (finrank K H) 4653 0 0) := by rw [hH]; exact hp
  have out := separated_tangent_frozen_prefix (eL.prod eR) support hd (tangentPlanes K) hcontain
    (by omega) hp' (b := 373962) (by
      change 373962 = 0 ∨ (∑ j : Bool, finrank K (Q j)) + _ + _ + _ < _
      rw [hsum,hB,Nat.choose_eq_fast_choose]
      decide +kernel)
  change CubicOrbitRank Q 4653 0 373962
    ((∑ j : Bool, finrank K (Q j)) + ordinaryCubicNominal (finrank K (B × H)) 4653 0 373962) at out
  rw [hsum,hB] at out
  exact out


set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

open PacketData
open BDD.GeneralDegree.Multiway BDD.GeneralDegree.ExteriorOrbit ExteriorSquare

private def suffix332 : MixedPath :=
  .split (⟨4,330,383298,8853,[],.cone,false,(0)⟩) (⟨378785,8542,(0)⟩) $
  .split (⟨4,329,378785,13055,[],.cone,false,(0)⟩) (⟨374402,12438,(0)⟩) $
  .split (⟨4,328,374402,16821,[],.cone,false,(0)⟩) (⟨370066,16146,(0)⟩) $
  .split (⟨4,327,370066,20482,[],.cone,false,(0)⟩) (⟨365586,20320,(0)⟩) $
  .split (⟨4,326,365586,24800,[],.cone,false,(0)⟩) (⟨361208,24415,(0)⟩) $
  .split (⟨4,325,361208,28793,[],.cone,false,(0)⟩) (⟨356850,28430,(0)⟩) $
  .split (⟨4,324,356850,32788,[],.cone,false,(0)⟩) (⟨352431,32689,(0)⟩) $
  .split (⟨4,323,352431,37108,[],.cone,false,(0)⟩) (⟨348194,36546,(0)⟩) $
  .split (⟨4,322,348194,40783,[],.cone,false,(0)⟩) (⟨344057,40003,(0)⟩) $
  .split (⟨4,321,344057,44140,[],.cone,false,(0)⟩) (⟨339725,44024,(0)⟩) $
  .split (⟨4,320,339725,48356,[],.cone,false,(0)⟩) (⟨335440,48180,(0)⟩) $
  .split (⟨4,319,335440,52465,[],.cone,false,(0)⟩) (⟨331441,51514,(0)⟩) $
  .split (⟨4,318,331441,55513,[],.cone,false,(0)⟩) (⟨327222,55300,(0)⟩) $
  .split (⟨4,317,327222,59519,[],.cone,false,(0)⟩) (⟨323023,59326,(0)⟩) $
  .split (⟨4,316,323023,63525,[],.cone,false,(0)⟩) (⟨319081,62643,(0)⟩) $
  .split (⟨4,315,319081,66585,[],.cone,false,(0)⟩) (⟨314895,66512,(0)⟩) $
  .split (⟨4,314,314895,70698,[],.cone,false,(0)⟩) (⟨311017,69783,(0)⟩) $
  .split (⟨4,313,311017,73661,[],.cone,false,(0)⟩) (⟨307053,73082,(0)⟩) $
  .split (⟨4,312,307053,77046,[],.cone,false,(0)⟩) (⟨302926,77033,(0)⟩) $
  .split (⟨4,311,302926,81160,[],.cone,false,(0)⟩) (⟨298871,81010,(0)⟩) $
  .split (⟨4,310,298871,85065,[],.cone,false,(0)⟩) (⟨294810,85011,(0)⟩) $
  .split (⟨4,309,294810,89072,[],.cone,false,(0)⟩) (⟨290769,89036,(0)⟩) $
  .split (⟨4,308,290769,93077,[],.cone,false,(0)⟩) (⟨286979,92368,(0)⟩) $
  .split (⟨4,307,286979,96158,[],.cone,false,(0)⟩) (⟨283054,95930,(0)⟩) $
  .split (⟨4,306,283054,99855,[],.cone,false,(0)⟩) (⟨279123,99722,(0)⟩) $
  .split (⟨4,305,279123,103653,[],.cone,false,(0)⟩) (⟨275415,102930,(0)⟩) $
  .split (⟨4,304,275415,106638,[],.cone,false,(0)⟩) (⟨271548,106467,(0)⟩) $
  .split (⟨4,303,271548,110334,[],.cone,false,(0)⟩) (⟨267650,110332,(0)⟩) $
  .split (⟨4,302,267650,114230,[],.cone,false,(0)⟩) (⟨263948,113718,(0)⟩) $
  .split (⟨4,301,263948,117420,[],.cone,false,(0)⟩) (⟨260365,116628,(0)⟩) $
  .split (⟨4,300,260365,120211,[],.cone,false,(0)⟩) (⟨256625,119964,(0)⟩) $
  .split (⟨4,299,256625,123704,[],.cone,false,(0)⟩) (⟨252954,123326,(0)⟩) $
  .split (⟨4,298,252954,126997,[],.cone,false,(0)⟩) (⟨249277,126712,(0)⟩) $
  .split (⟨4,297,249277,130389,[],.cone,false,(0)⟩) (⟨245619,130122,(0)⟩) $
  .split (⟨4,296,245619,133780,[],.cone,false,(0)⟩) (⟨241906,133752,(0)⟩) $
  .split (⟨4,295,241906,137465,[],.cone,false,(0)⟩) (⟨238360,137012,(0)⟩) $
  .split (⟨4,294,238360,140558,[],.cone,false,(0)⟩) (⟨234710,140490,(0)⟩) $
  .split (⟨4,293,234710,144140,[],.cone,false,(0)⟩) (⟨231177,143796,(0)⟩) $
  .split (⟨4,292,231177,147329,[],.cone,false,(0)⟩) (⟨227687,146930,(0)⟩) $
  .split (⟨4,291,227687,150420,[],.cone,false,(0)⟩) (⟨224167,150184,(0)⟩) $
  .split (⟨4,290,224167,153704,[],.cone,false,(0)⟩) (⟨220835,152979,(0)⟩) $
  .split (⟨4,289,220835,156311,[],.cone,false,(0)⟩) (⟨217328,156182,(0)⟩) $
  .split (⟨4,288,217328,159689,[],.cone,false,(0)⟩) (⟨213864,159504,(0)⟩) $
  .split (⟨4,287,213864,162968,[],.cone,false,(0)⟩) (⟨210371,162942,(0)⟩) $
  .split (⟨4,286,210371,166435,[],.cone,false,(0)⟩) (⟨207064,165925,(0)⟩) $
  .split (⟨4,285,207064,169232,[],.cone,false,(0)⟩) (⟨203680,169024,(0)⟩) $
  .split (⟨4,284,203680,172408,[],.cone,false,(0)⟩) (⟨200433,171862,(0)⟩) $
  .split (⟨4,283,200433,175109,[],.cone,false,(0)⟩) (⟨197251,174440,(0)⟩) $
  .split (⟨4,282,197251,177622,[],.cone,false,(0)⟩) (⟨193875,177604,(0)⟩) $
  .split (⟨4,281,193875,180980,[],.cone,false,(0)⟩) (⟨190518,180976,(0)⟩) $
  .split (⟨4,280,190518,184333,[],.cone,false,(0)⟩) (⟨187390,183715,(0)⟩) $
  .split (⟨4,279,187390,186843,[],.cone,false,(0)⟩) (⟨184140,186660,(0)⟩) $
  .split (⟨4,278,184140,189910,[],.cone,false,(0)⟩) (⟨180978,189534,(0)⟩) $
  .split (⟨4,277,180978,192696,[],.cone,false,(0)⟩) (⟨177834,192336,(0)⟩) $
  .split (⟨4,276,177834,195480,[],.cone,false,(0)⟩) (⟨174639,195342,(0)⟩) $
  .split (⟨4,275,174639,198537,[],.cone,false,(0)⟩) (⟨171600,198002,(0)⟩) $
  .split (⟨4,274,171600,201041,[],.cone,false,(0)⟩) (⟨168647,200318,(0)⟩) $
  .split (⟨4,273,168647,203271,[],.cone,false,(0)⟩) (⟨165529,203110,(0)⟩) $
  .split (⟨4,272,165529,206228,[],.cone,false,(0)⟩) (⟨162452,206013,(0)⟩) $
  .split (⟨4,271,162452,209090,[],.cone,false,(0)⟩) (⟨159348,209024,(0)⟩) $
  .split (⟨4,270,159348,212128,[],.cone,false,(0)⟩) (⟨156330,211873,(0)⟩) $
  .split (⟨4,269,156330,214891,[],.cone,false,(0)⟩) (⟨153330,214650,(0)⟩) $
  .split (⟨4,268,153330,217650,[],.cone,false,(0)⟩) (⟨150281,217623,(0)⟩) $
  .split (⟨4,267,150281,220672,[],.cone,false,(0)⟩) (⟨147295,220524,(0)⟩) $
  .split (⟨4,266,147295,223510,[],.cone,false,(0)⟩) (⟨144305,223441,(0)⟩) $
  .split (⟨4,265,144305,226431,[],.cone,false,(0)⟩) (⟨141510,225846,(0)⟩) $
  .split (⟨4,264,141510,228641,[],.cone,false,(0)⟩) (⟨138578,228532,(0)⟩) $
  .split (⟨4,263,138578,231464,[],.cone,false,(0)⟩) (⟨135708,231236,(0)⟩) $
  .split (⟨4,262,135708,234106,[],.cone,false,(0)⟩) (⟨132834,233956,(0)⟩) $
  .split (⟨4,261,132834,236830,[],.cone,false,(0)⟩) (⟨129978,236692,(0)⟩) $
  .split (⟨4,260,129978,239548,[],.cone,false,(0)⟩) (⟨127335,238839,(0)⟩) $
  .split (⟨4,259,127335,241482,[],.cone,false,(0)⟩) (⟨124579,241176,(0)⟩) $
  .split (⟨4,258,124579,243932,[],.cone,false,(0)⟩) (⟨121819,243703,(0)⟩) $
  .split (⟨4,257,121819,246463,[],.cone,false,(0)⟩) (⟨119248,245734,(0)⟩) $
  .split (⟨4,256,119248,248305,[],.cone,false,(0)⟩) (⟨116544,248038,(0)⟩) $
  .split (⟨4,255,116544,250742,[],.cone,false,(0)⟩) (⟨113815,250614,(0)⟩) $
  .split (⟨4,254,113815,253343,[],.cone,false,(0)⟩) (⟨111252,252783,(0)⟩) $
  .split (⟨4,253,111252,255346,[],.cone,false,(0)⟩) (⟨108537,255304,(0)⟩) $
  .split (⟨4,252,108537,258019,[],.cone,false,(0)⟩) (⟨105861,257924,(0)⟩) $
  .split (⟨4,251,105861,260600,[],.cone,false,(0)⟩) (⟨103412,259890,(0)⟩) $
  .split (⟨4,250,103412,262339,[],.cone,false,(0)⟩) (⟨100875,261955,(0)⟩) $
  .split (⟨4,249,100875,264492,[],.cone,false,(0)⟩) (⟨98272,264368,(0)⟩) $
  .split (⟨4,248,98272,266971,[],.cone,false,(0)⟩) (⟨95790,266548,(0)⟩) $
  .split (⟨4,247,95790,269030,[],.cone,false,(0)⟩) (⟨93366,268496,(0)⟩) $
  .split (⟨4,246,93366,270920,[],.cone,false,(0)⟩) (⟨90856,270705,(0)⟩) $
  .split (⟨4,245,90856,273215,[],.cone,false,(0)⟩) (⟨88445,272766,(0)⟩) $
  .split (⟨4,244,88445,275177,[],.cone,false,(0)⟩) (⟨86071,274679,(0)⟩) $
  .split (⟨4,243,86071,277053,[],.cone,false,(0)⟩) (⟨83592,276930,(0)⟩) $
  .split (⟨4,242,83592,279409,[],.cone,false,(0)⟩) (⟨81191,279114,(0)⟩) $
  .split (⟨4,241,81191,281515,[],.cone,false,(0)⟩) (⟨78807,281230,(0)⟩) $
  .split (⟨4,240,78807,283614,[],.cone,false,(0)⟩) (⟨76380,283518,(0)⟩) $
  .split (⟨4,239,76380,285945,[],.cone,false,(0)⟩) (⟨74090,285500,(0)⟩) $
  .split (⟨4,238,74090,287790,[],.cone,false,(0)⟩) (⟨71876,287178,(0)⟩) $
  .split (⟨4,237,71876,289392,[],.cone,false,(0)⟩) (⟨69520,289264,(0)⟩) $
  .split (⟨4,236,69520,291620,[],.cone,false,(0)⟩) (⟨67201,291441,(0)⟩) $
  .split (⟨4,235,67201,293760,[],.cone,false,(0)⟩) (⟨64860,293706,(0)⟩) $
  .split (⟨4,234,64860,296047,[],.cone,false,(0)⟩) (⟨62595,295825,(0)⟩) $
  .split (⟨4,233,62595,298090,[],.cone,false,(0)⟩) (⟨60347,297876,(0)⟩) $
  .split (⟨4,232,60347,300124,[],.cone,false,(0)⟩) (⟨58058,300091,(0)⟩) $
  .split (⟨4,231,58058,302380,[],.cone,false,(0)⟩) (⟨55825,302238,(0)⟩) $
  .split (⟨4,230,55825,304471,[],.cone,false,(0)⟩) (⟨53590,304393,(0)⟩) $
  .split (⟨4,229,53590,306628,[],.cone,false,(0)⟩) (⟨51525,306100,(0)⟩) $
  .split (⟨4,228,51525,308165,[],.cone,false,(0)⟩) (⟨49343,308044,(0)⟩) $
  .split (⟨4,227,49343,310226,[],.cone,false,(0)⟩) (⟨47216,309998,(0)⟩) $
  .split (⟨4,226,47216,312125,[],.cone,false,(0)⟩) (⟨45087,311960,(0)⟩) $
  .split (⟨4,225,45087,314089,[],.cone,false,(0)⟩) (⟨42975,313930,(0)⟩) $
  .split (⟨4,224,42975,316042,[],.cone,false,(0)⟩) (⟨41048,315387,(0)⟩) $
  .split (⟨4,223,41048,317314,[],.cone,false,(0)⟩) (⟨39025,317002,(0)⟩) $
  .split (⟨4,222,39025,319025,[],.cone,false,(0)⟩) (⟨36926,318996,(0)⟩) $
  .split (⟨4,221,36926,321095,[],.cone,false,(0)⟩) (⟨34918,320850,(0)⟩) $
  .split (⟨4,220,34918,322858,[],.cone,false,(0)⟩) (⟨32945,322564,(0)⟩) $
  .split (⟨4,219,32945,324537,[],.cone,false,(0)⟩) (⟨30952,324358,(0)⟩) $
  .split (⟨4,218,30952,326351,[],.cone,false,(0)⟩) (⟨29103,325797,(0)⟩) $
  .split (⟨4,217,29103,327646,[],.cone,false,(0)⟩) (⟨27125,327532,(0)⟩) $
  .split (⟨4,216,27125,329510,[],.cone,false,(0)⟩) (⟨25182,329346,(0)⟩) $
  .split (⟨4,215,25182,331289,[],.cone,false,(0)⟩) (⟨23220,331236,(0)⟩) $
  .split (⟨4,214,23220,333198,[],.cone,false,(0)⟩) (⟨21400,332775,(0)⟩) $
  .split (⟨4,213,21400,334595,[],.cone,false,(0)⟩) (⟨19525,334390,(0)⟩) $
  .split (⟨4,212,19525,336265,[],.cone,false,(0)⟩) (⟨17755,335800,(0)⟩) $
  .split (⟨4,211,17755,337570,[],.cone,false,(0)⟩) (⟨16036,337006,(0)⟩) $
  .split (⟨4,210,16036,338725,[],.cone,false,(0)⟩) (⟨14175,338638,(0)⟩) $
  .split (⟨4,209,14175,340499,[],.cone,false,(0)⟩) (⟨12331,340414,(0)⟩) $
  .split (⟨4,208,12331,342258,[],.cone,false,(0)⟩) (⟨10660,341709,(0)⟩) $
  .split (⟨4,207,10660,343380,[],.cone,false,(0)⟩) (⟨8832,343352,(0)⟩) $
  .split (⟨4,206,8832,345180,[],.cone,false,(0)⟩) (⟨7210,344589,(0)⟩) $
  .split (⟨4,205,7210,346211,[],.cone,false,(0)⟩) (⟨5535,345830,(0)⟩) $
  .split (⟨4,204,5535,347505,[],.cone,false,(0)⟩) (⟨3757,347483,(0)⟩) $
  .split (⟨4,203,3757,349261,[],.cone,false,(0)⟩) (⟨2030,349138,(0)⟩) $
  .split (⟨4,202,2030,350865,[],.cone,false,(0)⟩) (⟨303,350793,(0)⟩) $
  .terminal (⟨4,201,303,352520,[],.cone,false,(0)⟩) (.paired 348248 0 4272)

private def remainderPlans332 : Array PlanLiteral := #[
  { sourceId := 1, spec := ⟨210,1828,28,8832,[]⟩, rule := .prefix, base := .absorb },
  { sourceId := 2, spec := ⟨207,1778,22,3757,[]⟩, rule := .prefix, base := .absorb },
  { sourceId := 3, spec := ⟨205,1727,72,303,[]⟩, rule := .prefix, base := .absorb }]

private def links332 : List PlanLink :=
  [⟨true,124,false,0⟩,⟨true,127,false,1⟩,⟨true,129,false,2⟩]

private def parent332 : MixedState :=
  ⟨4,331,387826,4653,[⟨.multi 7,1⟩,⟨.multi 13,1⟩],.enhanced,false,-3⟩

private def projections332 : List (BlockMultiplicity × Projection) :=
  [(⟨.multi 7,1⟩,⟨2408,0,2408,false⟩),(⟨.multi 13,1⟩,⟨4628,0,4628,false⟩)]

private def right332 : RightSystem :=
  ⟨6154284,[(4528,994),(383298,4),(328,332),(1,2408),(1,4628)],4325,-3⟩

private def size332 (i : Fin projections332.length) :=
  sizes (i.val != 0)

/-- Replay the entire left branch of the original two-group historical record.
All other nonrectangular nodes are ordinary cubic overrides. -/
private theorem frozen_4_332_392499_left_branch {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) : CorrelatedAchieves K parent332 := by
  let step : InternalStep := ⟨383298,4325,0⟩
  let eligible := fun i => OrdinaryArchive.ordinaryChainCheck remainderPlans332
    [] (i+1) i
  have ht : OrdinaryArchive.ordinaryAnnotatedCheck remainderPlans332 eligible links332 suffix332 1 =
      true := by decide +kernel
  have left := OrdinaryArchive.ordinary_annotated_sound (K := K) remainderPlans332 hc
    (fun _ hi => OrdinaryArchive.ordinary_chain_sound remainderPlans332 hc (ids := []) (by simp [SeedsOK]) hi) ht
  have hw := frozen_4_332_392499_left (K := K) hc
  obtain ⟨g,hg⟩ := hw
  refine sound_forward_enhanced_cubic (K := K)
    (step := step) (child := suffix332.state) (right := right332)
    (ps := projections332) (by decide +kernel) rfl (by decide +kernel)
    size332 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (rank := 6149956) (by decide +kernel) ?_ left
  let idx (z : Σ i : Fin projections332.length, Fin (projections332.get i).1.count) : Bool :=
    z.1.val != 0
  have hi : Function.Surjective idx := by
    intro x
    cases x
    · exact ⟨⟨⟨0,by decide +kernel⟩,⟨0,by decide +kernel⟩⟩,rfl⟩
    · exact ⟨⟨⟨1,by decide +kernel⟩,⟨0,by decide +kernel⟩⟩,rfl⟩
  let f (j : Bool) :=
    (forwardCubicSpace (K := K) (H := Fin 334 → K) (s := sizes j)
      (by cases j <;> decide) (by rw [finrank_coord]; cases j <;> decide)).map
      (exteriorPower.map 3 (g j).toLinearMap)
  refine ⟨g ∘ idx,?_⟩
  change CubicMixedRank (⨆ i, f (idx i)) 4528 328 383298 6149956
  rw [hi.iSup_comp]
  exact hg


private abbrev CubicAmbient (K : Type*) :=
  (Support K 7 × Support K 13) × (Fin 292 → K)

private def residualSize (j : Bool) : ℕ := if j then 307 else 319

private theorem placed_tangent332 {K : Type*} [Field K] (j : Bool) :
    OrbitRelated
      (cubicGroup (H := Fin (residualSize j) → K)
        (((forwardTuple K (s := sizes j) (by cases j <;> decide)).common 1).planes))
      (cubicGroup (H := Fin 292 → K) (tangentPlanes K j)) := by
  let L := Support K 7
  let R := Support K 13
  let H := Fin 292 → K
  have hL : finrank K L = 15 := by change finrank K ((Fin 14 → K) × K) = _; simp [Module.finrank_prod]
  have hR : finrank K R = 27 := by change finrank K ((Fin 26 → K) × K) = _; simp [Module.finrank_prod]
  have hH : finrank K H = 292 := finrank_coord K _
  cases j
  · let e : (L × (Fin 319 → K)) ≃ₗ[K] CubicAmbient K :=
      ((LinearEquiv.refl K L).prodCongr
        (LinearEquiv.ofFinrankEq (Fin 319 → K) (R × H) (by simp [Module.finrank_prod,hR,hH]))).trans
        (LinearEquiv.prodAssoc K L R H).symm
    refine ⟨e, map_cubicGroup_of_inclusions _ (LinearMap.inl K L R) e ?_⟩
    apply LinearMap.ext
    intro x
    simp [e]
    rfl
  · let e : (R × (Fin 307 → K)) ≃ₗ[K] CubicAmbient K :=
      (((LinearEquiv.refl K R).prodCongr
        (LinearEquiv.ofFinrankEq (Fin 307 → K) (L × H) (by simp [Module.finrank_prod,hL,hH]))).trans
        (LinearEquiv.prodAssoc K R L H).symm).trans
        ((LinearEquiv.prodComm K R L).prodCongr (LinearEquiv.refl K H))
    refine ⟨e,map_cubicGroup_of_inclusions _ (LinearMap.inr K L R) e ?_⟩
    apply LinearMap.ext
    intro x
    simp [e]
    exact ⟨rfl,rfl⟩

private def dualParent332 : MixedState :=
  ⟨332,3,4653,387826,[⟨.multi 7,1⟩,⟨.multi 13,1⟩],.tangent,true,-6⟩

private def dualChild332 : MixedState :=
  ⟨332,2,0,18517,[⟨.multi 7,1⟩,⟨.multi 13,1⟩],.cone,true,0⟩

private def dualProjections332 : List (BlockMultiplicity × Projection) :=
  [(⟨.multi 7,1⟩,⟨6895,21,6874,true⟩),(⟨.multi 13,1⟩,⟨12649,39,12610,true⟩)]

private def dualRight332 : RightSystem :=
  ⟨6154284,[(4653,994),(0,332),(373962,4),(1,6874),(1,12610)],13864,-6⟩

open BDD.GeneralDegree.FixedRectangular

private theorem frozen_4_332_392499_right_branch {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) : CorrelatedAchieves K dualParent332 := by
  classical
  let H := Coord K 334
  let step : InternalStep := ⟨0,13864,0⟩
  let ps := dualProjections332
  let G := Σ i : Fin ps.length, Fin (ps.get i).1.count
  let j (i : Fin ps.length) : Bool := i.val != 0
  have hn : finrank K H = 334 := finrank_coord K _
  have models (i : Fin ps.length) : ∃ (M : SplitModel K H _ _
      (correlatedTemplateAt K 332 3 .tangent true (ps.get i).1.block)
      (correlatedTemplateAt K 332 2 .cone true (ps.get i).1.block)
      (ps.get i).2.right (ps.get i).2.continues)
      (W : Fin (sizes (j i)) → Submodule K H),
      (∀ z, finrank K (W z) = 331) ∧ M.right = (⨆ z, wedgePiece (W z) 330) ∧
      OrbitRelated (cubicGroup (H := Fin 292 → K) (tangentPlanes K (j i)))
        (⨆ z, wedgePiece (W z).dualAnnihilator 2) := by
    have e : (ps.get i).1.block = .multi (sizes (j i)) := by decide +kernel +revert
    have ec : (ps.get i).2.continues = true := by decide +kernel +revert
    have er : (ps.get i).2.right = sizes (j i)*994-loss (sizes (j i)) := by decide +kernel +revert
    rw [e,ec,er]
    generalize ej : j i = flag
    cases flag
    · obtain ⟨M,W,hw,he,hr⟩ := reverseTangent_replay_model (K := K) (H := H)
        (s := 7) (a := 319) (by decide) hn
      exact ⟨M,W,hw,he,(placed_tangent332 (K := K) false).symm.trans hr⟩
    · obtain ⟨M,W,hw,he,hr⟩ := reverseTangent_replay_model (K := K) (H := H)
        (s := 13) (a := 307) (by decide) hn
      exact ⟨M,W,hw,he,(placed_tangent332 (K := K) true).symm.trans hr⟩
  choose M W hw hM hQ using models
  let idx (z : G) := j z.1
  have hi : Function.Surjective idx := by
    intro x
    cases x
    · exact ⟨⟨⟨0,by decide +kernel⟩,⟨0,by decide +kernel⟩⟩,rfl⟩
    · exact ⟨⟨⟨1,by decide +kernel⟩,⟨0,by decide +kernel⟩⟩,rfl⟩
  have he : finrank K (CubicAmbient K) = finrank K (Dual K H) := by
    rw [Subspace.dual_finrank_eq,hn]
    change finrank K ((((Fin 14 → K) × K) × ((Fin 26 → K) × K)) × (Fin 292 → K)) = _
    simp [Module.finrank_prod]
  let e := LinearEquiv.ofFinrankEq (CubicAmbient K) (Dual K H) he
  let Q (z : G) := ⨆ i, wedgePiece (W z.1 i).dualAnnihilator 2
  -- Reindex the original two labelled cubic witnesses on the actual block slots.
  have prem : CubicOrbitRank (fun z : G => cubicGroup (H := Fin 292 → K) (tangentPlanes K (idx z)))
      4653 0 373962 6140414 := by
    obtain ⟨g,hg⟩ := frozen_4_332_392499_right (K := K) hc
    refine ⟨g ∘ idx,?_⟩
    let F (i : Bool) := (cubicGroup (H := Fin 292 → K) (tangentPlanes K i)).map
      (exteriorPower.map 3 (g i).toLinearMap)
    change CubicMixedRank (⨆ z, F (idx z)) 4653 0 373962 6140414
    rwa [hi.iSup_comp]
  have rightRank : CubicOrbitRank Q 4653 0 373962 6140414 :=
    prem.transport_retemplate e (fun z => (hQ z.1).symm)
  let vol : (⋀[K]^(finrank K H) H) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (by rw [exteriorPower.finrank_eq,Nat.choose_self,Module.finrank_self])
  obtain ⟨X,hX⟩ := plane_of_dimension (K := K) (H := H) 332 (by omega)
  obtain ⟨Y,hY⟩ := plane_of_dimension (K := K) (H := H) 331 (by omega)
  obtain ⟨Z,hZ⟩ := plane_of_dimension (K := K) (H := H) 330 (by omega)
  have wr := dual_cubic_right_tangent_family (G := G) (a := 4653) (b := 387826)
    (α := 0) (β := 13864) hn X Y Z hX hY hZ (fun z => W z.1) (fun z => hw z.1)
    vol hn.symm rightRank
  have rightBudget : 6140414+13864 = dualRight332.nominal := by decide +kernel
  rw [rightBudget,hn] at wr
  have hRightTemplate : (fun z : G => ⨆ i, wedgePiece (W z.1 i) 330) =
      fun z => (M z.1).right := funext fun z => (hM z.1).symm
  rw [hRightTemplate] at wr
  have child : CorrelatedAchieves K dualChild332 :=
    Terminal.groupedSquare_correlated_achieves (allocation := [1,0])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hcap : (334 : ℕ).choose 3 = capacity 331 3 := by
    rw [← replayCapacity_eq,Nat.choose_eq_fast_choose]
    decide +kernel
  rw [hcap] at wr
  exact InternalStep.sound_correlated_core (k := 330) (step := step) (ps := ps)
    hn (by decide +kernel) rfl (by decide +kernel) M X Y Z hX hY hZ wr child

theorem frozen_4_332_392499_root {K : Type*} [Field K] [CharZero K]
    (hc : BDD.Computations.ComputeOK) : AchievesRoot K ⟨4,332,392499⟩ := by
  exact RootStep.sound_correlated
    (step := ⟨false,387826,4673,[⟨.multi 7,1⟩,⟨.multi 13,1⟩],-3,-6⟩)
    (by decide +kernel) (frozen_4_332_392499_left_branch hc)
    (frozen_4_332_392499_right_branch hc)


end
end BDD.GeneralDegree.CubicAlternative
