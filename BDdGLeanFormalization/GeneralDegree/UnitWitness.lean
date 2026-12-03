module

public import BDdGLeanFormalization.GeneralDegree.UnitOrbitTransport
public import BDdGLeanFormalization.GeneralDegree.UnitMixedRank
import Mathlib.Tactic

/-! # Transport of entire unit witnesses and reindexing of their slots -/

open Module exteriorPower
namespace BDD.GeneralDegree.UnitTransfer

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup V] [Module K V]

/-- The image of one exterior template under one ambient equivalence. -/
noncomputable abbrev moved {p : ℕ} (Q : Submodule K (⋀[K]^p H)) (g : H ≃ₗ[K] V) :
    Submodule K (⋀[K]^p V) := Q.map (exteriorPower.map p g.toLinearMap)

theorem moved_finrank {p : ℕ} (Q : Submodule K (⋀[K]^p H)) (g : H ≃ₗ[K] V) :
    finrank K (moved Q g) = finrank K Q :=
  (extEquiv p g).finrank_map_eq Q

/-- A mixed witness in a chosen hyperplane, with a single map per unit. -/
def Witness (p a b m r : ℕ) (U : Submodule K (⋀[K]^(p+1) H)) : Prop :=
  ∃ (T : Fin a → Submodule K H) (C : Fin b → Submodule K H) (g : Fin m → H ≃ₗ[K] H),
    (∀ i, finrank K (T i) = p+1) ∧ (∀ i, finrank K (C i) = p) ∧
      r ≤ finrank K ↥(((⨆ i, wedgePiece (T i) p) ⊔ ⨆ i, wedgePiece (C i) p) ⊔
        ExteriorOrbit.orbitSum (fun _ => U) g)

/-- Transport tangent and cone planes with one common coordinate change,
and compose each unit map with the fixed identification of its template. -/
theorem Witness.transport {p a b m r : ℕ}
    {U : Submodule K (⋀[K]^(p+1) H)} {W : Submodule K (⋀[K]^(p+1) V)}
    (h : Witness p a b m r U) (d : H ≃ₗ[K] V) (e : V ≃ₗ[K] H)
    (he : moved W e = U) : Witness p a b m r W := by
  obtain ⟨T,C,g,ht,hc,hr⟩ := h
  refine ⟨fun i => (T i).map d.toLinearMap, fun i => (C i).map d.toLinearMap,
    fun i => (e.trans (g i)).trans d, fun i => (d.finrank_map_eq _).trans (ht i),
    fun i => (d.finrank_map_eq _).trans (hc i), ?_⟩
  let S := ((⨆ i, wedgePiece (T i) p) ⊔ ⨆ i, wedgePiece (C i) p) ⊔
    ExteriorOrbit.orbitSum (fun _ => U) g
  have hS : moved S d =
      (((⨆ i, wedgePiece ((T i).map d.toLinearMap) p) ⊔
          ⨆ i, wedgePiece ((C i).map d.toLinearMap) p) ⊔
        ExteriorOrbit.orbitSum (fun _ => W) (fun i => (e.trans (g i)).trans d)) := by
    simp only [moved,S,ExteriorOrbit.orbitSum,Submodule.map_sup,Submodule.map_iSup,
      RankCertificate.map_wedgePiece_equiv]
    congr 1
    exact iSup_congr fun i => by
      change moved (moved U (g i)) d = moved W ((e.trans (g i)).trans d)
      rw [← he]
      simp only [moved, exterior_submodule_map_trans]
  rw [← hS, moved_finrank]
  exact hr

theorem Witness.transport_related {p a b m r : ℕ}
    {U : Submodule K (⋀[K]^(p+1) H)} {W : Submodule K (⋀[K]^(p+1) V)}
    (h : Witness p a b m r U) (d : H ≃ₗ[K] V)
    (o : OrbitRelated U W) : Witness p a b m r W := by
  obtain ⟨e, he⟩ := o.symm
  exact h.transport d e he

/-- The choice of template is immaterial when no unit slot survives. -/
theorem Witness.replace_empty {p a b m r : ℕ}
    {U W : Submodule K (⋀[K]^(p+1) H)} (hm : m = 0)
    (h : Witness p a b m r U) : Witness p a b m r W := by
  subst m
  obtain ⟨T,C,g,ht,hc,hr⟩ := h
  have ho (Q : Submodule K (⋀[K]^(p+1) H)) :
      ExteriorOrbit.orbitSum (fun _ => Q) g = ⊥ := iSup_of_empty _
  rw [ho U, sup_bot_eq] at hr
  refine ⟨T,C,g,ht,hc,?_⟩
  rwa [ho W, sup_bot_eq]

variable [CharZero K]

theorem unitMixedRank_iff_witness_of_available {p h a b m r : ℕ} {tag : GroupTag}
    (ha : m = 0 ∨ Available (p+1) h tag) :
    UnitMixedRank K (p+1) h a b m tag r ↔ Witness p a b m r (templateAt K (p+1) h tag) := by
  unfold UnitMixedRank Witness
  have hw (W : Submodule K (ExteriorSquare.Coord K (p+1+h))) :
      PureCone.cone (p+1) W = wedgePiece W p := degreeFiltration_succ _ _
  simp only [ha, true_and, Nat.add_sub_cancel]
  have he (T : Fin a → Submodule K (ExteriorSquare.Coord K (p+1+h)))
      (C : Fin b → Submodule K (ExteriorSquare.Coord K (p+1+h))) :
      ((⨆ i, PureCone.cone (p+1) (T i)) ⊔ ⨆ j, PureCone.cone (p+1) (C j)) =
      ((⨆ i, wedgePiece (T i) p) ⊔ ⨆ j, wedgePiece (C j) p) :=
    congrArg₂ (· ⊔ ·) (iSup_congr fun i => hw (T i)) (iSup_congr fun i => hw (C i))
  constructor <;> rintro ⟨T,C,g,ht,hc,hr⟩
  · exact ⟨T,C,g,ht,hc,(congrArg (fun X : Submodule K (⋀[K]^(p+1) _) =>
      r ≤ finrank K ↥(X ⊔ ExteriorOrbit.orbitSum (fun _ => templateAt K (p+1) h tag) g))
      (he T C)).mp hr⟩
  · exact ⟨T,C,g,ht,hc,(congrArg (fun X : Submodule K (⋀[K]^(p+1) _) =>
      r ≤ finrank K ↥(X ⊔ ExteriorOrbit.orbitSum (fun _ => templateAt K (p+1) h tag) g))
      (he T C)).mpr hr⟩

theorem unitMixedRank_iff_witness {p h a b m r : ℕ} {tag : GroupTag}
    (ha : Available (p+1) h tag) :
    UnitMixedRank K (p+1) h a b m tag r ↔ Witness p a b m r (templateAt K (p+1) h tag) :=
  unitMixedRank_iff_witness_of_available (.inr ha)

omit [CharZero K] in
/-- Renumber a sum of tangent and cone families with literal finite counts. -/
theorem witness_of_families {I J : Type*} [Fintype I] [Fintype J]
    {p a b m r : ℕ} {U : Submodule K (⋀[K]^(p+1) H)}
    (T : I → Submodule K H) (C : J → Submodule K H) (g : Fin m → H ≃ₗ[K] H)
    (hi : Fintype.card I = a) (hj : Fintype.card J = b)
    (ht : ∀ i, finrank K (T i) = p+1) (hc : ∀ i, finrank K (C i) = p)
    (hr : r ≤ finrank K ↥(((⨆ i, wedgePiece (T i) p) ⊔ ⨆ j, wedgePiece (C j) p) ⊔
      ExteriorOrbit.orbitSum (fun _ => U) g)) : Witness p a b m r U := by
  let e := (finCongr hi.symm).trans (Fintype.equivFin I).symm
  let f := (finCongr hj.symm).trans (Fintype.equivFin J).symm
  refine ⟨T ∘ e,C ∘ f,g,fun i => ht _,fun i => hc _,?_⟩
  change r ≤ finrank K ↥(((⨆ i, wedgePiece (T (e i)) p) ⊔ ⨆ i, wedgePiece (C (f i)) p) ⊔
    ExteriorOrbit.orbitSum (fun _ => U) g)
  rwa [e.surjective.iSup_comp (fun i => wedgePiece (T i) p),
    f.surjective.iSup_comp (fun i => wedgePiece (C i) p)]

end
end BDD.GeneralDegree.UnitTransfer
