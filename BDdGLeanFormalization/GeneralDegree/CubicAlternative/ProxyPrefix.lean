module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.CubicSeparated
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ProxyPlacement
import Mathlib.Tactic

open Module Set exteriorPower

namespace BDD.GeneralDegree.CubicAlternative

open Multiway UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [Infinite K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

abbrev ProxySlot (a c s : ℕ) := Fin a ⊕ (Fin c ⊕ Fin s)

def proxyRows {a c s : ℕ} : ProxySlot a c s → ℕ
  | .inl _ | .inr (.inr _) => 3
  | .inr (.inl _) => 2

theorem cubic_proxy_frames {a c s : ℕ} (hn : 6 ≤ finrank K H)
    (h : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) (a+s) c 0
      (ordinaryCubicNominal (finrank K H) (a+s) c 0))
    {J : Type*} [Fintype J] (r : J → ℕ)
    (e : ∀ j, Fin (r j) ↪ Σ i : ProxySlot a c s, Fin (proxyRows i))
    (hrank : ∀ j, r j ≤ finrank K H) :
    let I := ProxySlot a c s
    let d : I → ℕ := proxyRows
    ∃ v : (i : I) → Fin (d i) → H,
      (∀ i, LinearIndependent K (v i)) ∧
      (∀ j, LinearIndependent K (fun k : Fin (r j) => v (e j k).1 (e j k).2)) ∧
      iSupIndep (fun i => wedgePiece (Submodule.span K (range (v i))) 2) := by
  classical
  let I := ProxySlot a c s
  let d : I → ℕ := proxyRows
  let target := ordinaryCubicNominal (finrank K H) (a+s) c 0
  obtain ⟨T,C,B,hT,hC,_,hr⟩ := cubicMixedRank_iff_planes.mp h
  have hz : (⨆ i : Fin 0, powerPiece (B i) 3) = ⊥ := iSup_of_empty _
  rw [hz,sup_bot_eq, PureCone.iSup_partition (fun i : Fin (a+s) => wedgePiece (T i) 2)] at hr
  let U : I → Submodule K H :=
    Sum.elim (fun i => T (i.castAdd s)) (Sum.elim C fun j => T (j.natAdd a))
  have hU (i : I) : finrank K (U i) = d i := by
    rcases i with i|i|i
    · exact hT _
    · exact hC _
    · exact hT _
  choose v _ hv using fun i => full_frame_of_plane (hU i)
  have hw : ∃ v : (i : I) → Fin (d i) → H,
      target ≤ finrank K ↥(⨆ i, wedgePiece (Submodule.span K (range (v i))) 2) := by
    refine ⟨v,?_⟩
    rw [iSup_congr (fun i => congrArg (fun U => wedgePiece U 2) (hv i)),iSup_sum,iSup_sum]
    change _ ≤ finrank K ↥((⨆ i : Fin a, wedgePiece (T (i.castAdd s)) 2) ⊔
      ((⨆ i, wedgePiece (C i) 2) ⊔ (⨆ j : Fin s, wedgePiece (T (j.natAdd a)) 2)))
    rw [sup_comm (⨆ i, wedgePiece (C i) 2),← sup_assoc]
    exact hr
  obtain ⟨v',hv',hg',hr'⟩ := cubic_wedge_rank_with_group_frames (finBasis K H)
    (d := d) (fun i => by
      rw [Fintype.card_fin]
      rcases i with _|_|_
      · change 3 ≤ finrank K H; omega
      · change 2 ≤ finrank K H; omega
      · change 3 ≤ finrank K H; omega)
    hw r e (fun j => by rw [Fintype.card_fin]; exact hrank j)
  let S (i : I) := wedgePiece (Submodule.span K (range (v' i))) 2
  have wdim (i : I) : finrank K (S i) =
      match i with | .inl _ | .inr (.inr _) => 3*finrank K H-8 | .inr (.inl _) => finrank K H-2 := by
    have hvd := (finrank_span_eq_card (hv' i)).trans (Fintype.card_fin _)
    rcases i with i|i|i
    · exact CubicPiece.finrank_space .tangent _ hvd hn
    · exact CubicPiece.finrank_space .cone _ hvd hn
    · exact CubicPiece.finrank_space .tangent _ hvd hn
  have hi : iSupIndep S := by
    apply indep_of_sum_finrank
    have he : (∑ i, finrank K (S i)) = target := by
      simp only [wdim]
      change (∑ i : Fin a ⊕ (Fin c ⊕ Fin s), _) = _
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,target,
        ordinaryCubicNominal,Nat.mul_zero,Nat.add_zero]
      change a * (3 * finrank K H - 8) + (c * (finrank K H - 2) + s * (3 * finrank K H - 8)) = _
      ring
    rw [he]
    exact hr'
  exact ⟨v',hv',hg',hi⟩

/-- Substitute a family of actual marked spaces into disjoint collections of
independent tangent proxies. Full-frame conditions are imposed separately for
each collection on the same polynomial rank locus. -/
theorem cubic_prefix_replacing_proxy_family {J : Type*} [Fintype J] {a c t : ℕ}
    (hn : 6 ≤ finrank K H) (s : J → ℕ) (pick : (Σ j, Fin (s j)) ↪ Fin t)
    (hs : ∀ j, 3*s j ≤ finrank K H) (Q : J → Submodule K (⋀[K]^3 H))
    (h : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) (a+t) c 0
        (ordinaryCubicNominal (finrank K H) (a+t) c 0))
    (place : ∀ j (w : Fin (s j) → Fin 3 → H),
      LinearIndependent K (fun z : Σ _ : Fin (s j), Fin 3 => w z.1 z.2) →
      ∃ g : H ≃ₗ[K] H, (Q j).map (exteriorPower.map 3 g.toLinearMap) ≤
        ⨆ i, wedgePiece (Submodule.span K (range (w i))) 2) :
    ∃ g : J → H ≃ₗ[K] H,
      CubicMixedRank (⨆ j, (Q j).map (exteriorPower.map 3 (g j).toLinearMap)) a c 0
        ((∑ j, finrank K (Q j)) + ordinaryCubicNominal (finrank K H) a c 0) := by
  classical
  let I := ProxySlot a c t
  let d : I → ℕ := proxyRows
  let basisPick (j : J) : (Σ _ : Fin (s j), Fin 3) ↪ Σ i : I, Fin (d i) :=
    ⟨fun z => ⟨.inr (.inr (pick ⟨j,z.1⟩)),z.2⟩, by
      intro x y he
      obtain ⟨h₁,h₂⟩ := Sigma.mk.inj_iff.mp he
      have hh := pick.injective (Sum.inr.inj (Sum.inr.inj h₁))
      obtain hxy : x.1 = y.1 := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
      exact Sigma.ext hxy h₂⟩
  let enc (j : J) : Fin (s j*3) ≃ (Σ _ : Fin (s j), Fin 3) :=
    finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨v,hv,hg,hi⟩ := cubic_proxy_frames hn h (fun j => s j*3)
    (fun j => (enc j).toEmbedding.trans (basisPick j)) (fun j => by have := hs j; omega)
  let W (j : J) (i : Fin (s j)) := v (.inr (.inr (pick ⟨j,i⟩)))
  have hW (j : J) : LinearIndependent K (fun z : Σ _ : Fin (s j), Fin 3 => W j z.1 z.2) := by
    have hl := (hg j).comp (enc j).symm (enc j).symm.injective
    convert hl using 1
    funext z
    have he := (enc j).apply_symm_apply z
    change v (basisPick j z).1 (basisPick j z).2 =
      v (basisPick j (enc j ((enc j).symm z))).1 (basisPick j (enc j ((enc j).symm z))).2
    rw [he]
  choose g hQ using fun j => place j (W j) (hW j)
  let S (i : I) := wedgePiece (Submodule.span K (range (v i))) 2
  let Q' (j : J) := (Q j).map (exteriorPower.map 3 (g j).toLinearMap)
  let ids (j : J) : Set I := range (fun i : Fin (s j) => Sum.inr (.inr (pick ⟨j,i⟩)))
  have hle (j : J) : Q' j ≤ ⨆ i ∈ ids j, S i := by
    rw [iSup_range]
    exact hQ j
  have hQind : iSupIndep Q' := by
    rw [iSupIndep_def]
    intro j
    let others := ⋃ (k : J) (_ : k ≠ j), ids k
    have hd : Disjoint (ids j) others := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hy
      obtain ⟨hkj,hk⟩ := mem_iUnion.mp hk
      obtain ⟨l,he⟩ := hk
      exact hkj (congrArg Sigma.fst (pick.injective (Sum.inr.inj (Sum.inr.inj he))))
    have hd' := hi.disjoint_biSup_biSup' hd (Set.toFinite (ids j))
    refine hd'.mono (hle j) (iSup_le fun k => iSup_le fun hkj => (hle k).trans ?_)
    exact iSup_le (fun i => iSup_le fun hki =>
      le_iSup_of_le i (le_iSup_of_le (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hkj,hki⟩⟩) le_rfl))
  let T (i : Fin a) := Submodule.span K (range (v (.inl i)))
  let C (i : Fin c) := Submodule.span K (range (v (.inr (.inl i))))
  let R (i : Fin a ⊕ Fin c) : I := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) i
  let P (i : Fin t) : I := .inr (.inr i)
  have hR : Function.Injective R := by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))
  have hd : Disjoint (range P) (range R) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨(j|j),he⟩ <;> cases he
  have hdis := hi.disjoint_biSup_biSup' hd (Set.finite_range P)
  rw [iSup_range,iSup_range] at hdis
  have hQP : (⨆ j, Q' j) ≤ ⨆ i, S (P i) :=
    iSup_le fun j => (hQ j).trans (iSup_le fun i => le_iSup (S ∘ P) (pick ⟨j,i⟩))
  have hRdim : finrank K ↥(⨆ i, S (R i)) = ordinaryCubicNominal (finrank K H) a c 0 := by
    change finrank K ↥(⨆ i, (S ∘ R) i) = _
    rw [finrank_iSup_of_indep _ (hi.comp hR),Fintype.sum_sum_type]
    have ht (i : Fin a) : finrank K (S (R (.inl i))) = 3*finrank K H-8 :=
      CubicPiece.finrank_space .tangent _
        ((finrank_span_eq_card (hv (.inl i))).trans (Fintype.card_fin _)) hn
    have hc (i : Fin c) : finrank K (S (R (.inr i))) = finrank K H-2 :=
      CubicPiece.finrank_space .cone _
        ((finrank_span_eq_card (hv (.inr (.inl i)))).trans (Fintype.card_fin _)) hn
    change (∑ i : Fin a, finrank K (S (R (.inl i)))) +
      (∑ i : Fin c, finrank K (S (R (.inr i)))) = _
    simp only [ht,hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,ordinaryCubicNominal,Nat.mul_zero,Nat.add_zero]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (⨆ j, Q' j) (⨆ i, S (R i))
  rw [(hdis.mono_left hQP).eq_bot,finrank_bot,add_zero,hRdim,finrank_iSup_of_indep _ hQind] at hsum
  simp_rw [show ∀ j, finrank K (Q' j) = finrank K (Q j) from
    fun j => (extEquiv 3 (g j)).finrank_map_eq (Q j)] at hsum
  refine ⟨g,(cubicMixedRank_iff_planes_with_background _).mpr
    ⟨T,C,Fin.elim0,fun i => (finrank_span_eq_card (hv (.inl i))).trans (Fintype.card_fin _),
      fun i => (finrank_span_eq_card (hv (.inr (.inl i)))).trans (Fintype.card_fin _),
      fun i => i.elim0,?_⟩⟩
  have h0 : (⨆ i : Fin 0, powerPiece ((Fin.elim0 i : Submodule K H)) 3) = ⊥ := iSup_of_empty _
  rw [h0,sup_bot_eq]
  have he : (⨆ i, S (R i)) = (⨆ i, wedgePiece (T i) 2) ⊔ ⨆ i, wedgePiece (C i) 2 := by
    rw [iSup_sum]
    rfl
  rw [← he]
  exact hsum.ge
/-- Replace the designated independent proxy tangents by a single actual
marked subspace. Its full frame constraint and the original ordinary
rank are attained simultaneously on the same frame parameters. -/
theorem cubic_prefix_replacing_proxy {a c s : ℕ} (hn : 6 ≤ finrank K H)
    (hs : 3*s ≤ finrank K H) (Q : Submodule K (⋀[K]^3 H))
    (h : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) (a+s) c 0
      (ordinaryCubicNominal (finrank K H) (a+s) c 0))
    (hgroup : ∀ w : Fin s → Fin 3 → H,
      LinearIndependent K (fun z : Σ _ : Fin s, Fin 3 => w z.1 z.2) →
      ∃ g : H ≃ₗ[K] H, Q.map (exteriorPower.map 3 g.toLinearMap) ≤
        ⨆ i, wedgePiece (Submodule.span K (range (w i))) 2) :
    CubicMixedRank Q a c 0 (finrank K Q + ordinaryCubicNominal (finrank K H) a c 0) := by
  let pick : (Σ _ : Unit, Fin s) ↪ Fin s :=
    ⟨Sigma.snd, fun ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ hij => congrArg (Sigma.mk ()) hij⟩
  obtain ⟨g,hr⟩ := cubic_prefix_replacing_proxy_family hn (fun _ : Unit => s) pick
    (fun _ => hs) (fun _ => Q) h (fun _ => hgroup)
  let Q' := Q.map (exteriorPower.map 3 (g ()).toLinearMap)
  have he : (⨆ i : Unit, Q.map (exteriorPower.map 3 (g i).toLinearMap)) = Q' :=
    iSup_unique _
  rw [he] at hr
  have res := hr.map_equiv (g ()).symm
  have hback : Q'.map (exteriorPower.map 3 (g ()).symm.toLinearMap) = Q :=
    (Submodule.map_symm_eq_iff (extEquiv 3 (g ()))).mpr rfl
  simpa only [hback,Fintype.sum_unique] using res

end
end BDD.GeneralDegree.CubicAlternative
