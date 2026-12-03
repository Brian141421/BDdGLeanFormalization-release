module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.SeedContainment
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.CubicSeparated
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare Set

namespace BDD.GeneralDegree.CubicAlternative

open PacketData

@[expose] public section

universe u
variable {K H V : Type u} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private abbrev OrdinaryIndex (a c b : ℕ) := (Fin a ⊕ Fin c) ⊕ Fin b

private noncomputable def ordinarySpaces {a c b : ℕ} (T : Fin a → Submodule K V)
    (C : Fin c → Submodule K V) (B : Fin b → Submodule K V) :
    OrdinaryIndex a c b → Submodule K (⋀[K]^3 V) :=
  Sum.elim (fun i => wedgePiece (Sum.elim T C i) 2) (fun i => powerPiece (B i) 3)

omit [FiniteDimensional K V] in
private theorem ordinary_iSup {a c b : ℕ} (T : Fin a → Submodule K V)
    (C : Fin c → Submodule K V) (B : Fin b → Submodule K V) :
    (⨆ i, ordinarySpaces T C B i) =
      (((⨆ i, wedgePiece (T i) 2) ⊔ (⨆ i, wedgePiece (C i) 2)) ⊔
        ⨆ i, powerPiece (B i) 3) := by
  rw [ordinarySpaces,iSup_sum,iSup_sum]
  rfl

private theorem ordinary_sum_rank {a c b : ℕ} (hn : 6 ≤ finrank K V)
    (T : Fin a → Submodule K V) (C : Fin c → Submodule K V) (B : Fin b → Submodule K V)
    (hT : ∀ i, finrank K (T i) = 3) (hC : ∀ i, finrank K (C i) = 2)
    (hB : ∀ i, finrank K (B i) = 4) :
    (∑ i, finrank K (ordinarySpaces T C B i)) = ordinaryCubicNominal (finrank K V) a c b := by
  classical
  change (∑ i : (Fin a ⊕ Fin c) ⊕ Fin b, _) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have dT (i : Fin a) : finrank K (ordinarySpaces T C B (.inl (.inl i))) = 3*finrank K V-8 :=
    CubicPiece.finrank_space .tangent _ (hT i) hn
  have dC (i : Fin c) : finrank K (ordinarySpaces T C B (.inl (.inr i))) = finrank K V-2 :=
    CubicPiece.finrank_space .cone _ (hC i) hn
  have dB (i : Fin b) : finrank K (ordinarySpaces T C B (.inr i)) = 4 :=
    CubicPiece.finrank_space .cofactor _ (hB i) hn
  rw [Finset.sum_congr rfl (fun i _ => dT i),Finset.sum_congr rfl (fun i _ => dC i),
    Finset.sum_congr rfl (fun i _ => dB i)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ordinaryCubicNominal]
  change a*(3*finrank K V-8) + c*(finrank K V-2) + b*4 = _
  ring

private theorem cubic_independent_of_planes {a c b : ℕ} (hn : 6 ≤ finrank K V)
    (T : Fin a → Submodule K V) (C : Fin c → Submodule K V) (B : Fin b → Submodule K V)
    (hT : ∀ i, finrank K (T i) = 3) (hC : ∀ i, finrank K (C i) = 2)
    (hB : ∀ i, finrank K (B i) = 4) (hi : iSupIndep (ordinarySpaces T C B)) :
    CubicMixedRank (⊥ : Submodule K (⋀[K]^3 V)) a c b (ordinaryCubicNominal (finrank K V) a c b) := by
  apply cubicMixedRank_iff_planes.mpr
  refine ⟨T,C,B,hT,hC,hB,?_⟩
  rw [← ordinary_iSup,finrank_iSup_of_indep _ hi,ordinary_sum_rank hn T C B hT hC hB]

private theorem cubic_independent_planes {a c b : ℕ} (hn : 6 ≤ finrank K V)
    (h : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 V)) a c b
      (ordinaryCubicNominal (finrank K V) a c b)) :
    ∃ (T : Fin a → Submodule K V) (C : Fin c → Submodule K V) (B : Fin b → Submodule K V),
      (∀ i, finrank K (T i) = 3) ∧ (∀ i, finrank K (C i) = 2) ∧
      (∀ i, finrank K (B i) = 4) ∧ iSupIndep (ordinarySpaces T C B) := by
  obtain ⟨T,C,B,hT,hC,hB,hr⟩ := cubicMixedRank_iff_planes.mp h
  refine ⟨T,C,B,hT,hC,hB,indep_of_sum_finrank _ ?_⟩
  rwa [ordinary_sum_rank hn T C B hT hC hB,ordinary_iSup]

/-- Preserve independent ordinary tangent, cone, and fixed cofactor pieces
when the exterior ambient gains unused coordinates. -/
theorem ordinary_cubic_extend_ambient {n n' a c b : ℕ} (hn : 6 ≤ n) (h : n ≤ n')
    (hw : OrdinaryCubicIndependent K n a c b) : OrdinaryCubicIndependent K n' a c b := by
  let H := Fin n → K
  let V := Fin (n'-n) → K
  have hnH : finrank K H = n := finrank_coord K _
  have hnHV : finrank K (H × V) = n' := by
    rw [Module.finrank_prod,hnH]
    have hv : finrank K V = n'-n := finrank_coord K _
    omega
  have hx : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) a c b
      (ordinaryCubicNominal (finrank K H) a c b) := by rw [hnH]; exact hw
  obtain ⟨T,C,B,hT,hC,hB,hi⟩ := cubic_independent_planes (by omega) hx
  let f := LinearMap.inl K H V
  have hf : Function.Injective f := LinearMap.inl_injective
  let Tc := fun i => (T i).map f
  let Cc := fun i => (C i).map f
  let Bc := fun i => (B i).map f
  have hi' := cubic_ambient_indep_with_fixed (V := V) (by omega : 3 ≤ finrank K H)
    (Sum.elim T C) (fun i => powerPiece (B i) 3) hi
  have his : iSupIndep (ordinarySpaces Tc Cc Bc) := by
    convert hi' using 1
    funext i
    rcases i with (i|i)|i
    · rfl
    · rfl
    · exact (powerPiece_map_linear f (B i) 3).symm
  have hd (U : Submodule K H) : finrank K (U.map f) = finrank K U :=
    (Submodule.equivMapOfInjective _ hf U).finrank_eq.symm
  have hres := cubic_independent_of_planes (by omega : 6 ≤ finrank K (H × V)) Tc Cc Bc
    (fun i => (hd _).trans (hT i)) (fun i => (hd _).trans (hC i))
    (fun i => (hd _).trans (hB i)) his
  rw [hnHV] at hres
  let e : (H × V) ≃ₗ[K] (Fin n' → K) :=
    LinearEquiv.ofFinrankEq _ _ (hnHV.trans (finrank_coord K n').symm)
  have hh := hres.map_equiv e
  rwa [Submodule.map_bot] at hh

/-- Choose ordinary slots from an independent cubic family. Any needed
extra cones use separate unused tangent slots. -/
theorem ordinary_cubic_select {n a₀ c₀ b₀ a c b : ℕ} (hn : 6 ≤ n)
    (ha : a ≤ a₀) (hac : a+c ≤ a₀+c₀) (hb : b ≤ b₀)
    (hw : OrdinaryCubicIndependent K n a₀ c₀ b₀) : OrdinaryCubicIndependent K n a c b := by
  let V := Fin n → K
  have hV : finrank K V = n := finrank_coord K _
  have hx : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 V)) a₀ c₀ b₀
      (ordinaryCubicNominal (finrank K V) a₀ c₀ b₀) := by rw [hV]; exact hw
  obtain ⟨T,C,B,hT,hC,hB,hi⟩ := cubic_independent_planes (by omega) hx
  let d := min c c₀
  have hd : d ≤ c₀ := min_le_right _ _
  have hd₁ : d ≤ c := min_le_left _ _
  have ht : a+(c-d) ≤ a₀ := by dsimp [d]; omega
  let E : Fin c ≃ Fin d ⊕ Fin (c-d) := (finCongr (show c = d+(c-d) by omega)).trans finSumFinEquiv.symm
  let j (i : Fin (c-d)) : Fin a₀ := (i.natAdd a).castLE ht
  choose C' hC' using fun i : Fin (c-d) =>
    UnitTransfer.plane_of_dimension (K := K) (H := T (j i)) 2 (by rw [hT]; decide)
  let Z (i : Fin (c-d)) := (C' i).map (T (j i)).subtype
  have hZ (i) : Z i ≤ T (j i) := by
    rintro _ ⟨x,_,rfl⟩
    exact x.prop
  have dz (i) : finrank K (Z i) = 2 :=
    (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm.trans (hC' i)
  let Y (i : Fin c) := Sum.elim (fun k => C (k.castLE hd)) Z (E i)
  have dY (i) : finrank K (Y i) = 2 := by
    have h : ∀ j : Fin d ⊕ Fin (c-d), finrank K ↥(Sum.elim (fun k => C (k.castLE hd)) Z j) = 2 := by
      rintro (k|k)
      · exact hC _
      · exact dz k
    exact h (E i)
  let pick : OrdinaryIndex a c b → OrdinaryIndex a₀ c₀ b₀
    | .inl (.inl i) => .inl (.inl (i.castLE ha))
    | .inl (.inr i) => Sum.elim (fun k => .inl (.inr (k.castLE hd))) (fun k => .inl (.inl (j k))) (E i)
    | .inr i => .inr (i.castLE hb)
  have hinj : Function.Injective pick := by
    rintro ((i|i)|i) ((k|k)|k) he
    all_goals simp only [pick] at he
    · exact congrArg (fun z => Sum.inl (Sum.inl z)) (Fin.castLE_injective _ (Sum.inl.inj (Sum.inl.inj he)))
    · cases hk : E k with
      | inl z => rw [hk] at he; cases he
      | inr z =>
        rw [hk] at he
        have hv := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj he))
        change i.val = a+z.val at hv
        omega
    · cases he
    · cases hi : E i with
      | inl z => rw [hi] at he; cases he
      | inr z =>
        rw [hi] at he
        have hv := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj he))
        change a+z.val = k.val at hv
        omega
    · apply congrArg (fun z => Sum.inl (Sum.inr z))
      apply E.injective
      rcases hi : E i with z|z <;> rcases hk : E k with w|w <;> rw [hi,hk] at he
      · exact congrArg Sum.inl (Fin.castLE_injective _ (Sum.inr.inj (Sum.inl.inj he)))
      · cases he
      · cases he
      · have hv := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj he))
        change a+z.val = a+w.val at hv
        exact congrArg Sum.inr (Fin.ext (by omega))
    · cases hi : E i <;> rw [hi] at he <;> cases he
    · cases he
    · cases hk : E k <;> rw [hk] at he <;> cases he
    · exact congrArg Sum.inr (Fin.castLE_injective _ (Sum.inr.inj he))
  have hi' : iSupIndep (ordinarySpaces (fun i => T (i.castLE ha)) Y (fun i => B (i.castLE hb))) := by
    apply (hi.comp hinj).mono
    intro t
    rcases t with (i|i)|i
    · exact le_rfl
    · change wedgePiece (Y i) 2 ≤ ordinarySpaces T C B (pick (.inl (.inr i)))
      cases he : E i with
      | inl k => simp only [Y,pick,he,Sum.elim_inl]; exact le_rfl
      | inr k => simp only [Y,pick,he,Sum.elim_inr]; exact wedge_cubic_mono (hZ k)
    · exact le_rfl
  have ho := cubic_independent_of_planes (by omega : 6 ≤ finrank K V) _ _ _
    (fun i => hT _) dY (fun i => hB _) hi'
  rwa [hV] at ho

/-- A seed covers the requested ordinary counts with the existing
cofactor slots and possible tangent-to-cone conversions. -/
theorem ordinary_seed_cover_of_rank [CharZero K] (i : Fin 54) (hi : SeedRankOK i)
    {n a c b : ℕ} (hn : 6 ≤ (seedAt i).n) (he : (seedAt i).extras.size = 0)
    (hen : (seedAt i).n ≤ n) (ha : a ≤ (seedAt i).a)
    (hac : a+c ≤ (seedAt i).a+(seedAt i).c) (hb : b ≤ (seedAt i).b) :
    OrdinaryCubicIndependent K n a c b :=
  ordinary_cubic_select (by omega) ha hac hb
    (ordinary_cubic_extend_ambient hn hen (ordinary_seed_of_rank i hn he hi))

end
end BDD.GeneralDegree.CubicAlternative
