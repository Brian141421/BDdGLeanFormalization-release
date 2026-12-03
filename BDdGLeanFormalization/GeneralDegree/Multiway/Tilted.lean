module

public import BDdGLeanFormalization.GeneralDegree.Multiway.Extensions
public import BDdGLeanFormalization.GeneralDegree.FixedRectangular.RootModel
import Mathlib.Tactic

/-! Graph models and transfers for an ordered family with arbitrary motions. -/

open Module exteriorPower exteriorPower.Hyperplane Set

namespace BDD.GeneralDegree.Multiway

open UnitTransfer

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

namespace RankedTuple

variable {s k c : ℕ} (S : RankedTuple K H s k c) (u : Fin s → H)

noncomputable def tiltedSlot (i : Fin s) :
    Submodule K ((⋀[K]^(k+2) H) × (⋀[K]^(k+1) H)) :=
  GraphTransfer.graphSum (wedgePiece (S.planes i) (k+1)) (wedgePiece (S.planes i) k).subtype
    ((wedgeRight (k+1) (u i)).domRestrict (wedgePiece (S.planes i) k))

noncomputable def tilted : Submodule K ((⋀[K]^(k+2) H) × (⋀[K]^(k+1) H)) :=
  ⨆ i, S.tiltedSlot u i

noncomputable def rootPlanes (i : Fin s) : Submodule K (H×K) := outside (S.planes i) (u i)

theorem tilted_join :
    (S.tilted u).map (join (k+1)) = ⨆ i, wedgePiece (S.rootPlanes u i) (k+1) := by
  rw [tilted,Submodule.map_iSup]
  exact iSup_congr fun i => (wedgePiece_outside _ _ _).symm

theorem tilted_right :
    PureCone.rightTrace (S.tilted u) = ⨆ i, wedgePiece (S.planes i) k := by
  rw [PureCone.rightTrace,tilted,Submodule.map_iSup]
  exact iSup_congr fun i => (GraphTransfer.map_snd_graphSum _ _ _).trans (Submodule.range_subtype _)

/-- Every common tangent vector contributes its actual difference of
motions to the left kernel. This permits all pairs, with no distinguished slot. -/
theorem pair_transfer_mem {i j : Fin s} {x : ⋀[K]^(k+1) H}
    (hi : x ∈ wedgePiece (S.planes i) k) (hj : x ∈ wedgePiece (S.planes j) k) :
    wedgeRight (k+1) (u i) x - wedgeRight (k+1) (u j) x ∈
      PureCone.leftTrace (S.tilted u) := by
  have hm (a : Fin s) (h : x ∈ wedgePiece (S.planes a) k) :
      (wedgeRight (k+1) (u a) x,x) ∈ S.tilted u := by
    apply Submodule.mem_iSup_of_mem a
    exact (GraphTransfer.mem_graphSum_iff _ _ _ _ _).mpr
      ⟨0,Submodule.zero_mem _,⟨x,h⟩,zero_add _,rfl⟩
  change (wedgeRight (k+1) (u i) x - wedgeRight (k+1) (u j) x,0) ∈ S.tilted u
  simpa [Prod.sub_def] using (S.tilted u).sub_mem (hm i hi) (hm j hj)

theorem cones_le_left :
    (⨆ i, wedgePiece (S.planes i) (k+1)) ≤ PureCone.leftTrace (S.tilted u) := by
  apply iSup_le
  intro i x hx
  change (x,0) ∈ S.tilted u
  apply Submodule.mem_iSup_of_mem i
  exact (GraphTransfer.mem_graphSum_iff _ _ _ _ _).mpr ⟨x,hx,0,by simp,rfl⟩

variable [FiniteDimensional K H]

/-- A root model realizes the same planes on both sides of the graph
decomposition in an arbitrary identified hyperplane. -/
noncomputable def rootBlock {j : ℕ} (S : RankedTuple K H s (j+1) c) (u : Fin s → H)
    (e : H ≃ₗ[K] V) : FixedRectangular.RootBlock K V j s := by
  refine {
    piece := (S.tilted u).map ((extEquiv (j+3) e).prodCongr (extEquiv (j+2) e)).toLinearMap
    basePlanes := fun i => (S.planes i).map e.toLinearMap
    base_dim := fun i => (e.finrank_map_eq _).trans (S.plane_dim i)
    rootPlanes := fun i => (S.rootPlanes u i).map (e.prodCongr (LinearEquiv.refl K K)).toLinearMap
    root_dim := fun i => ((e.prodCongr (LinearEquiv.refl K K)).finrank_map_eq _).trans
      ((finrank_outside _ _).trans (congrArg (·+1) (S.plane_dim i)))
    right_eq := ?_
    joined := ?_
  }
  · rw [SmallBlocks.rightTrace_map_between,S.tilted_right,Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv _ _ _
  · rw [← join_map_subspace,S.tilted_join,Submodule.map_iSup]
    exact iSup_congr fun i => RankCertificate.map_wedgePiece_equiv _ _ _


/-- If the explicitly constructed transfer span realizes the nominal loss
outside the ordinary cones, it is the entire left kernel along with those cones. -/
theorem tilted_exact_of_disjoint {A : Type*} [Fintype A]
    (i j : A → Fin s) (x : A → ⋀[K]^(k+1) H)
    (hi : ∀ a, x a ∈ wedgePiece (S.planes (i a)) k)
    (hj : ∀ a, x a ∈ wedgePiece (S.planes (j a)) k)
    (hcard : Fintype.card A = loss s)
    (hli : LinearIndependent K
      (fun a => wedgeRight (k+1) (u (i a)) (x a) - wedgeRight (k+1) (u (j a)) (x a)))
    (hdis : Disjoint (⨆ r, wedgePiece (S.planes r) (k+1))
      (Submodule.span K (range
        (fun a => wedgeRight (k+1) (u (i a)) (x a) - wedgeRight (k+1) (u (j a)) (x a))))) :
    PureCone.leftTrace (S.tilted u) =
      (⨆ r, wedgePiece (S.planes r) (k+1)) ⊔
      Submodule.span K (range
        (fun a => wedgeRight (k+1) (u (i a)) (x a) - wedgeRight (k+1) (u (j a)) (x a))) := by
  symm
  have hspan : Submodule.span K (range
      (fun a => wedgeRight (k+1) (u (i a)) (x a) - wedgeRight (k+1) (u (j a)) (x a))) ≤
        PureCone.leftTrace (S.tilted u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact S.pair_transfer_mem u (hi a) (hj a)
  apply Submodule.eq_of_le_of_finrank_le (sup_le (S.cones_le_left u) hspan)
  have hU : finrank K (S.tilted u) ≤ s*((k+2)*c+1) := by
    rw [(Submodule.equivMapOfInjective _ (join_injective (k+1)) (S.tilted u)).finrank_eq,S.tilted_join]
    apply SmallBlocks.finrank_fin_iSup_le
    intro r
    have hd : finrank K (S.rootPlanes u r) = k+2 := by rw [rootPlanes,finrank_outside,S.plane_dim]
    rw [finrank_tangent _ hd,Module.finrank_prod,Module.finrank_self,S.ambient,
      show k+1+c+1-(k+2)=c by omega]
    exact (Nat.add_comm _ _).le
  have hR : finrank K (PureCone.rightTrace (S.tilted u))+loss s = s*((k+1)*c+1) := by
    rw [S.tilted_right]
    exact S.tangent
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (⨆ r, wedgePiece (S.planes r) (k+1))
    (Submodule.span K (range
      (fun a => wedgeRight (k+1) (u (i a)) (x a) - wedgeRight (k+1) (u (j a)) (x a))))
  rw [hdis.eq_bot,finrank_bot,add_zero,S.cone,finrank_span_eq_card hli,hcard] at hdim
  rw [hdim]
  have hh : s*((k+2)*c+1)=s*((k+1)*c+1)+s*c := by ring
  apply Nat.le_of_add_le_add_right (b := finrank K (PureCone.rightTrace (S.tilted u)))
  calc
    _ = finrank K (S.tilted u) := (PureCone.finrank_trace _).symm
    _ ≤ s*((k+2)*c+1) := hU
    _ = _ := by rw [hh, ← hR]; ac_rfl

end RankedTuple

end
end BDD.GeneralDegree.Multiway
