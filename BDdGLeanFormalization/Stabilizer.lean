module

public import BDdGLeanFormalization.ExteriorTransvections
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Exterior powers under a pointwise stabilizer
-/

open Function Module Set Set.powersetCard
open scoped Classical

namespace exteriorPower

variable {K B H : Type*} [Field K] [AddCommGroup B] [Module K B]
  [AddCommGroup H] [Module K H] {q : ℕ}

/-- Stability under the exterior action of every automorphism fixing the first summand
pointwise. -/
@[expose] public def IsPointwiseStabilizerInvariant (W : Submodule K (⋀[K]^q (B × H))) : Prop :=
  ∀ g : (B × H) ≃ₗ[K] (B × H), (∀ x : B, g (x, 0) = (x, 0)) →
    W ≤ W.comap (map q g.toLinearMap)

/-- The kernel of the exterior projection onto the second summand. -/
@[expose] public noncomputable def stabilizerKernel (K B H : Type*) [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup H] [Module K H] (q : ℕ) : Submodule K (⋀[K]^q (B × H)) :=
  LinearMap.ker (map q (LinearMap.snd K B H))

private theorem transvection_preserves {β η : Type*}
    (bB : Basis β K B) (bH : Basis η K H) {W : Submodule K (⋀[K]^q (B × H))}
    (hW : IsPointwiseStabilizerInvariant W) {i : β ⊕ η} {j : η} (hij : i ≠ Sum.inr j) :
    W ≤ W.comap (transvectionDifference (bB.prod bH) q i (Sum.inr j)) := by
  let b := bB.prod bH
  have hzero : b.coord (Sum.inr j) (b i) = 0 := by
    rw [Basis.coord_apply, Basis.repr_self_apply, ite_eq_right hij]
  let g := LinearEquiv.transvection hzero
  have hfix : ∀ x : B, g (x, 0) = (x, 0) := by
    have hcoord : (b.coord (Sum.inr j)).comp (LinearMap.inl K B H) = 0 := by
      apply bB.ext
      intro k
      change b.coord (Sum.inr j) ((bB k, 0) : B × H) = 0
      have hk : b (Sum.inl k) = (bB k, 0) := by simp [b, Basis.prod_apply]
      rw [← hk, Basis.coord_apply, Basis.repr_self_apply]
      simp
    intro x
    rw [LinearEquiv.transvection.apply]
    have hx : b.coord (Sum.inr j) (x, 0) = 0 := LinearMap.congr_fun hcoord x
    simp [hx]
  intro x hx
  exact W.sub_mem (hW g hfix hx) hx

private theorem exists_stable_diagonal {V ι J : Type*} [AddCommGroup V] [Module K V]
    (b : Basis ι K V) (W : Submodule K V) (P : J → ι → Prop) (T : Finset J)
    (h : ∀ j ∈ T, ∃ f : V →ₗ[K] V, W ≤ W.comap f ∧
      ∀ s, f (b s) = if P j s then b s else 0) :
    ∃ f : V →ₗ[K] V, W ≤ W.comap f ∧
      ∀ s, f (b s) = if ∀ j ∈ T, P j s then b s else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, le_rfl, by simp⟩
  | @insert j T hj ih =>
    obtain ⟨f, hf, hf'⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨g, hg, hg'⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    refine ⟨f.comp g, fun x hx => hf (hg hx), fun s => ?_⟩
    rw [LinearMap.comp_apply, hg']
    by_cases hT : ∀ k ∈ T, P k s
    · rw [ite_eq_left hT, hf']
      simp only [Finset.forall_mem_insert, propext (iff_true_intro hT), and_true]
    · rw [ite_eq_right hT, map_zero]
      simp [hT]

private theorem mem_of_isolated_coefficient {V ι : Type*} [AddCommGroup V] [Module K V]
    [Fintype ι] (b : Basis ι K V) (W : Submodule K V) (f : V →ₗ[K] V) {x : V} {s : ι}
    (hfx : f x ∈ W) (hc : b.repr x s ≠ 0) (hother : ∀ t ≠ s, f (b t) ∈ W) :
    f (b s) ∈ W := by
  classical
  have hsum : ∑ t ∈ Finset.univ.erase s, b.repr x t • f (b t) ∈ W :=
    W.sum_mem fun t ht => W.smul_mem _ (hother t (Finset.ne_of_mem_erase ht))
  have heq := congrArg f (b.sum_repr x)
  simp only [map_sum, map_smul] at heq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)] at heq
  exact (W.smul_mem_iff hc).mp ((W.add_mem_iff_right hsum).mp (heq.symm ▸ hfx))

private theorem update_injective_of_notMem {ι : Type*} {v : Fin q → ι} (hv : Injective v)
    (p : Fin q) {i : ι} (hi : i ∉ Set.range v) : Injective (update v p i) := by
  intro a c hac
  by_cases ha : a = p <;> by_cases hc : c = p
  · exact ha.trans hc.symm
  · exact (hi ⟨c, by simpa [ha, hc] using hac.symm⟩).elim
  · exact (hi ⟨a, by simpa [ha, hc] using hac⟩).elim
  · exact hv (by simpa [ha, hc] using hac)

private theorem permute_tuple_mem {β η : Type*}
    (bB : Basis β K B) (bH : Basis η K H) {W : Submodule K (⋀[K]^q (B × H))}
    (hW : IsPointwiseStabilizerInvariant W) {u v : Fin q → β ⊕ η}
    (hu : Injective u) (hv : Injective v)
    (hslots : ∀ p i, u p = Sum.inl i ↔ v p = Sum.inl i)
    (hmem : ιMulti K q ((bB.prod bH) ∘ u) ∈ W) :
    ιMulti K q ((bB.prod bH) ∘ v) ∈ W := by
  classical
  let J := {p : Fin q // ∃ j : η, u p = Sum.inr j}
  have hJ (p : J) : ∃ j : η, v p = Sum.inr j := by
    cases he : v p with
    | inl i =>
      obtain ⟨j, hj⟩ := p.property
      rw [(hslots p i).2 he] at hj
      cases hj
    | inr j => exact ⟨j, rfl⟩
  choose a ha using fun p : J => p.property
  choose c hc using hJ
  have ha' : Injective a := by
    intro p r he
    exact Subtype.ext (hu (by rw [ha p, ha r, he]))
  have hc' : Injective c := by
    intro p r he
    exact Subtype.ext (hv (by rw [hc p, hc r, he]))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a c ha' hc'
  let g := (LinearEquiv.refl K B).prodCongr (bH.equiv bH σ)
  have hfix (x : B) : g (x, 0) = (x, 0) := by simp [g]
  have hg : g ∘ ((bB.prod bH) ∘ u) = (bB.prod bH) ∘ v := by
    funext p
    cases hp : u p with
    | inl i =>
      simp [hp, (hslots p i).1 hp, g, Basis.prod_apply]
    | inr j =>
      let p' : J := ⟨p, j, hp⟩
      have hau : u p = Sum.inr (a p') := ha p'
      have hcv : v p = Sum.inr (c p') := hc p'
      simp [hau, hcv, g, Basis.prod_apply, Basis.equiv_apply, hσ]
  have hm := hW g hfix hmem
  change map q g.toLinearMap (ιMulti K q ((bB.prod bH) ∘ u)) ∈ W at hm
  simpa only [map_apply_ιMulti, LinearEquiv.coe_coe, hg] using hm

private theorem exists_stable_pair_projector {β η : Type*} [LinearOrder (β ⊕ η)]
    (bB : Basis β K B) (bH : Basis η K H) {W : Submodule K (⋀[K]^q (B × H))}
    (hW : IsPointwiseStabilizerInvariant W) (i j : η) (hij : i ≠ j) :
    ∃ f : (⋀[K]^q (B × H)) →ₗ[K] (⋀[K]^q (B × H)), W ≤ W.comap f ∧
      ∀ t, f ((bB.prod bH).exteriorPower q t) =
        if Sum.inr j ∈ t ∧ Sum.inr i ∉ t then (bB.prod bH).exteriorPower q t else 0 := by
  have hij' : (Sum.inr i : β ⊕ η) ≠ Sum.inr j := fun h => hij (Sum.inr.inj h)
  let N := transvectionDifference (bB.prod bH) q
  refine ⟨(N (Sum.inr j) (Sum.inr i)).comp (N (Sum.inr i) (Sum.inr j)), ?_, ?_⟩
  · exact fun x hx => transvection_preserves bB bH hW hij'.symm
      (transvection_preserves bB bH hW hij' hx)
  · intro t
    rw [basis_apply K q (bB.prod bH), LinearMap.comp_apply]
    simpa only [mem_range_ofFinEmbEquiv_symm_iff_mem, ιMulti_family] using
      transvectionDifference_reverse (bB.prod bH) hij' (ofFinEmbEquiv.symm t).injective

private theorem eq_top_of_not_le_kernel_basis {β η : Type*} [Fintype β] [Fintype η]
    [LinearOrder (β ⊕ η)] (bB : Basis β K B) (bH : Basis η K H)
    (hH : q ≤ Fintype.card η) {W : Submodule K (⋀[K]^q (B × H))}
    (hW : IsPointwiseStabilizerInvariant W) (hn : ¬ W ≤ stabilizerKernel K B H q) :
    W = ⊤ := by
  classical
  let b := bB.prod bH
  let E := b.exteriorPower q
  let v (t : powersetCard (β ⊕ η) q) : Fin q → β ⊕ η := ofFinEmbEquiv.symm t
  have vinj (t) : Injective (v t) := (ofFinEmbEquiv.symm t).injective
  have vrange (t) (k) : k ∈ Set.range (v t) ↔ k ∈ t :=
    mem_range_ofFinEmbEquiv_symm_iff_mem t k
  have hE (t) : E t = ιMulti K q (b ∘ v t) := basis_apply K q b t
  let Hset : Finset (β ⊕ η) := Finset.univ.map Embedding.inr
  have hHset (k : β ⊕ η) : k ∈ Hset ↔ ∃ j : η, k = Sum.inr j := by
    cases k <;> simp [Hset]
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ W, map q (LinearMap.snd K B H) w ≠ 0 := by
    by_contra! h
    exact hn fun x hx => h x hx
  obtain ⟨s, hs, hc⟩ : ∃ s, Subtype.val s ⊆ Hset ∧ E.repr w s ≠ 0 := by
    by_contra! h
    apply hw'
    rw [← E.sum_repr w, map_sum]
    apply Finset.sum_eq_zero
    intro t _
    rw [map_smul]
    by_cases ht : Subtype.val t ⊆ Hset
    · rw [h t ht, zero_smul]
    · obtain ⟨k, hk, hk'⟩ := Finset.not_subset.mp ht
      obtain ⟨p, hp⟩ := (vrange t k).2 hk
      rw [hE, map_apply_ιMulti]
      have hz : (LinearMap.snd K B H ∘ (b ∘ v t)) p = 0 := by
        cases k with
        | inl i => simp [b, hp, Basis.prod_apply]
        | inr j => exact (hk' ((hHset _).2 ⟨j, rfl⟩)).elim
      have he : update (LinearMap.snd K B H ∘ (b ∘ v t)) p 0 =
          LinearMap.snd K B H ∘ (b ∘ v t) := by
        rw [← hz, update_eq_self]
      rw [← he, AlternatingMap.map_update_zero, smul_zero]
  have hP := exists_stable_pair_projector bB bH hW
  have hsright (p : Fin q) : ∃ j : η, v s p = Sum.inr j :=
    (hHset _).1 (hs ((vrange s _).1 (Set.mem_range_self p)))
  -- For one shear, discard exactly the monomials with its source present and another
  -- required index absent. The shear itself kills every monomial omitting its source.
  have hsingle (p : Fin q) (i : β) : ιMulti K q (b ∘ update (v s) p (Sum.inl i)) ∈ W := by
    obtain ⟨j, hj⟩ := hsright p
    let T := s.val.erase (Sum.inr j)
    let P (k : β ⊕ η) (t : powersetCard (β ⊕ η) q) := ¬ (Sum.inr j ∈ t ∧ k ∉ t)
    obtain ⟨D, hD, hD'⟩ := exists_stable_diagonal E W P T (by
      intro k hk
      obtain ⟨a, rfl⟩ := (hHset k).1 (hs (Finset.mem_of_mem_erase hk))
      have ha : a ≠ j := fun he => Finset.ne_of_mem_erase hk (congrArg Sum.inr he)
      obtain ⟨f, hf, hf'⟩ := hP a j ha
      refine ⟨LinearMap.id - f, ?_, fun t => ?_⟩
      · intro x hx
        change x - f x ∈ W
        exact W.sub_mem hx (hf hx)
      · have hfE : f (E t) = if Sum.inr j ∈ t ∧ Sum.inr a ∉ t then E t else 0 := hf' t
        simp only [LinearMap.sub_apply, LinearMap.id_apply, hfE, P]
        by_cases ht : Sum.inr j ∈ t ∧ Sum.inr a ∉ t <;> simp [ht])
    let N := transvectionDifference b q (Sum.inl i) (Sum.inr j)
    have hN : W ≤ W.comap N := transvection_preserves bB bH hW (by simp)
    have hd : D (E s) = E s := by
      rw [hD', ite_eq_left]
      exact fun k hk ht => ht.2 (Finset.mem_of_mem_erase hk)
    have hm := mem_of_isolated_coefficient E W (N.comp D) (hN (hD hw)) hc (by
      intro t ht
      rw [LinearMap.comp_apply, hD']
      by_cases hcond : ∀ k ∈ T, P k t
      · rw [ite_eq_left hcond, hE, transvectionDifference_apply_of_notMem]
        · exact W.zero_mem
        · intro hmem
          have hjt : Sum.inr j ∈ t.val := (vrange t _).1 hmem
          apply ht
          symm
          apply eq_iff_subset.mpr
          intro k hk
          by_cases he : k = Sum.inr j
          · simpa only [he] using hjt
          · by_contra hkt
            exact hcond k (Finset.mem_erase.mpr ⟨he, hk⟩) ⟨hjt, hkt⟩
      · rw [ite_eq_right hcond, map_zero]
        exact W.zero_mem)
    rw [LinearMap.comp_apply, hd, hE] at hm
    have hrepl := transvectionDifference_apply_of_eq (i := Sum.inl i) b (vinj s) p
    rw [hj] at hrepl
    exact hrepl ▸ hm

  -- Generate all mixed monomials by induction on the set of slots in the first summand.
  have hmixed (T : Finset (Fin q)) (u : Fin q → β ⊕ η) (hu : Injective u)
      (hT : ∀ p, p ∈ T ↔ ∃ i : β, u p = Sum.inl i) (hne : T.Nonempty) :
      ιMulti K q (b ∘ u) ∈ W := by
    induction T using Finset.strongInductionOn generalizing u with
    | _ T ih =>
      obtain ⟨p, hp⟩ := hne
      obtain ⟨i, hip⟩ := (hT p).1 hp
      by_cases hmore : (T.erase p).Nonempty
      · obtain ⟨j, hj⟩ : ∃ j : η, Sum.inr j ∉ Set.range u := by
          by_contra! hall
          let t := ofFinEmb q (β ⊕ η) ⟨u, hu⟩
          have hsub : Hset ⊆ t.val := fun k hk => by
            obtain ⟨j, rfl⟩ := (hHset k).1 hk
            exact (mem_ofFinEmb_iff_mem_range _ _ _ _).2 (hall j)
          have hlt : Hset ⊂ t.val := (Finset.ssubset_iff_of_subset hsub).2
            ⟨Sum.inl i, (mem_ofFinEmb_iff_mem_range _ _ _ _).2 ⟨p, hip⟩, by simp [hHset]⟩
          have hbad := Finset.card_lt_card hlt
          rw [card_eq t] at hbad
          exact (not_lt_of_ge hH) (by simpa [Hset] using hbad)
        let u' := update u p (Sum.inr j)
        have hu' : Injective u' := update_injective_of_notMem hu p hj
        have hT' (r) : r ∈ T.erase p ↔ ∃ a : β, u' r = Sum.inl a := by
          by_cases hr : r = p
          · subst r
            simp [u']
          · simp [u', hr, hT r]
        have hm := ih (T.erase p) (Finset.erase_ssubset hp) u' hu' hT' hmore
        have hN := transvection_preserves bB bH hW (i := Sum.inl i) (j := j) (by simp) hm
        change transvectionDifference b q (Sum.inl i) (Sum.inr j) (ιMulti K q (b ∘ u')) ∈ W at hN
        have he := transvectionDifference_apply_of_eq (i := Sum.inl i) b hu' p
        have hu'p : u' p = Sum.inr j := update_self p _ _
        rw [hu'p] at he
        have huu : update u' p (Sum.inl i) = u := by
          change update (update u p (Sum.inr j)) p (Sum.inl i) = u
          rw [update_idem, ← hip, update_eq_self]
        rwa [he, huu] at hN
      · apply permute_tuple_mem bB bH hW _ hu _ (hsingle p i)
        · exact update_injective_of_notMem (vinj s) p (fun hm => by
            obtain ⟨r, hr⟩ := hm
            obtain ⟨j, hj⟩ := hsright r
            rw [hj] at hr
            cases hr)
        · intro r a
          by_cases hr : r = p
          · subst r
            simp [hip]
          · obtain ⟨j, hj⟩ := hsright r
            rw [update_of_ne hr, hj]
            constructor
            · intro he
              cases he
            · intro he
              exact (hmore ⟨r, Finset.mem_erase.mpr ⟨hr, (hT r).2 ⟨a, he⟩⟩⟩).elim
  have hmixed_basis (t) (ht : ¬ t.val ⊆ Hset) : E t ∈ W := by
    obtain ⟨k, hk, hk'⟩ := Finset.not_subset.mp ht
    obtain ⟨p, hp⟩ := (vrange t k).2 hk
    let T := Finset.univ.filter fun r => ∃ i : β, v t r = Sum.inl i
    have hT (r) : r ∈ T ↔ ∃ i : β, v t r = Sum.inl i := by simp [T]
    have hpT : p ∈ T := by
      apply (hT p).2
      cases k with
      | inl i => exact ⟨i, hp⟩
      | inr j => exact (hk' ((hHset _).2 ⟨j, rfl⟩)).elim
    rw [hE]
    exact hmixed T (v t) (vinj t) hT ⟨p, hpT⟩
  have hpure : E s ∈ W := by
    by_cases he : s.val = Hset
    · -- In top degree the sole pure monomial is isolated by subtracting the mixed terms.
      apply mem_of_isolated_coefficient E W LinearMap.id hw hc
      intro t ht
      apply hmixed_basis t
      intro ht'
      exact ht (eq_iff_subset.mpr (he ▸ ht'))
    · obtain ⟨k, hk, hk'⟩ :=
        (Finset.ssubset_iff_of_subset hs).1 (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
      obtain ⟨i, rfl⟩ := (hHset k).1 hk
      let P (j : β ⊕ η) (t : powersetCard (β ⊕ η) q) := j ∈ t ∧ Sum.inr i ∉ t
      obtain ⟨D, hD, hD'⟩ := exists_stable_diagonal E W P s.val (by
        intro k hk
        obtain ⟨j, rfl⟩ := (hHset k).1 (hs hk)
        obtain ⟨f, hf, hf'⟩ := hP i j (fun hij => hk' (hij.symm ▸ hk))
        refine ⟨f, hf, fun t => ?_⟩
        have hfE : f (E t) = if Sum.inr j ∈ t ∧ Sum.inr i ∉ t then E t else 0 := hf' t
        rw [hfE]
        by_cases ht : Sum.inr j ∈ t ∧ Sum.inr i ∉ t <;> simp [P, ht])
      have hsD : D (E s) = E s := by
        rw [hD', ite_eq_left]
        exact fun j hj => ⟨hj, hk'⟩
      rw [← hsD]
      apply mem_of_isolated_coefficient E W D (hD hw) hc
      intro t ht
      rw [hD', ite_eq_right]
      · exact W.zero_mem
      · exact fun h => ht (eq_iff_subset.mpr (fun j hj => (h j hj).1)).symm
  apply top_unique
  rw [← E.span_eq, Submodule.span_le, Set.range_subset_iff]
  intro t
  by_cases ht : t.val ⊆ Hset
  · rw [hE] at hpure ⊢
    apply permute_tuple_mem bB bH hW (vinj s) (vinj t) _ hpure
    intro p i
    obtain ⟨j, hj⟩ := hsright p
    obtain ⟨j', hj'⟩ := (hHset _).1 (ht ((vrange t _).1 (Set.mem_range_self p)))
    simp [hj, hj']
  · exact hmixed_basis t ht

/-- An invariant submodule with nonzero image under exterior projection onto the complement
is the entire exterior power in the range `q ≤ finrank K H`. -/
public theorem eq_top_of_not_le_stabilizerKernel
    [FiniteDimensional K B] [FiniteDimensional K H] (hq : q ≤ finrank K H)
    {W : Submodule K (⋀[K]^q (B × H))} (hW : IsPointwiseStabilizerInvariant W)
    (h : ¬ W ≤ stabilizerKernel K B H q) : W = ⊤ := by
  let : LinearOrder (Fin (finrank K B) ⊕ Fin (finrank K H)) :=
    IsWellOrder.linearOrder WellOrderingRel
  exact eq_top_of_not_le_kernel_basis (finBasis K B) (finBasis K H) (by simpa using hq) hW h

/-- The kernel is invariant under the full pointwise stabilizer. -/
public theorem stabilizerKernel_invariant :
    IsPointwiseStabilizerInvariant (stabilizerKernel K B H q) := by
  intro g hg x hx
  let p := LinearMap.snd K B H
  let gH := p.comp (g.toLinearMap.comp (LinearMap.inr K B H))
  have hcomm : p.comp g.toLinearMap = gH.comp p := by
    apply LinearMap.ext
    rintro ⟨b, h⟩
    have hy : (b, h) = (b, 0) + (0, h) := by simp
    change (g (b, h)).2 = (g (0, h)).2
    rw [hy, map_add, hg]
    simp
  change map q p x = 0 at hx
  change map q p (map q g.toLinearMap x) = 0
  rw [← LinearMap.comp_apply, ← map_comp, hcomm, map_comp, LinearMap.comp_apply, hx, map_zero]

/-- The exterior projection kernel is proper in the stable range. -/
public theorem stabilizerKernel_ne_top [FiniteDimensional K H] (hq : q ≤ finrank K H) :
    stabilizerKernel K B H q ≠ ⊤ := by
  have hb : Nonempty (powersetCard (Fin (finrank K H)) q) :=
    powersetCard.nonempty_iff.mpr (by simpa using hq)
  obtain ⟨s⟩ := hb
  let e := (finBasis K H).exteriorPower q
  have hs : Function.Surjective (map q (LinearMap.snd K B H)) :=
    map_surjective (fun h => ⟨(0, h), rfl⟩)
  obtain ⟨x, hx⟩ := hs (e s)
  intro ht
  have hmem : x ∈ stabilizerKernel K B H q := ht.symm ▸ Submodule.mem_top
  exact e.ne_zero s (hx.symm.trans hmem)

/-- The exterior projection kernel is the greatest proper submodule invariant under
the pointwise stabilizer of the first summand. -/
public theorem isGreatest_proper_stabilizerInvariant
    [FiniteDimensional K B] [FiniteDimensional K H] (hq : q ≤ finrank K H) :
    IsGreatest {W : Submodule K (⋀[K]^q (B × H)) |
        IsPointwiseStabilizerInvariant W ∧ W ≠ ⊤} (stabilizerKernel K B H q) := by
  refine ⟨⟨stabilizerKernel_invariant, stabilizerKernel_ne_top hq⟩, ?_⟩
  intro W hW
  by_contra h
  exact hW.2 (eq_top_of_not_le_stabilizerKernel hq hW.1 h)

/-- When the first summand is zero, the exterior projection kernel is zero. -/
public theorem stabilizerKernel_eq_bot_of_subsingleton [Subsingleton B] :
    stabilizerKernel K B H q = ⊥ := by
  rw [stabilizerKernel, LinearMap.ker_eq_bot]
  exact map_injective_field (fun x y h => Prod.ext (Subsingleton.elim x.1 y.1) h)

/-- An invariant submodule is stable under the coordinate projector onto any nonempty
proper complement support. Here support consists of the second-summand indices occurring
in a basis monomial of the actual exterior power. -/
public theorem exists_stable_support_projector {β η : Type*} [Fintype η]
    [LinearOrder (β ⊕ η)] (bB : Basis β K B) (bH : Basis η K H)
    {W : Submodule K (⋀[K]^q (B × H))} (hW : IsPointwiseStabilizerInvariant W)
    (S : Finset η) (hS : S.Nonempty) (hfull : S ≠ Finset.univ) :
    ∃ f : (⋀[K]^q (B × H)) →ₗ[K] (⋀[K]^q (B × H)), W ≤ W.comap f ∧
      ∀ t, f ((bB.prod bH).exteriorPower q t) =
        if ∀ j : η, Sum.inr j ∈ t ↔ j ∈ S then (bB.prod bH).exteriorPower q t else 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hS
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra! ha
    exact hfull (Finset.eq_univ_iff_forall.mpr ha)
  let E := (bB.prod bH).exteriorPower q
  let P (j : η) (t : powersetCard (β ⊕ η) q) :=
    if j ∈ S then Sum.inr j ∈ t ∧ Sum.inr i₀ ∉ t else Sum.inr j₀ ∈ t ∧ Sum.inr j ∉ t
  have hp (j : η) : ∃ f : (⋀[K]^q (B × H)) →ₗ[K] (⋀[K]^q (B × H)),
      W ≤ W.comap f ∧ ∀ t, f (E t) = if P j t then E t else 0 := by
    by_cases hj : j ∈ S
    · obtain ⟨f, hf, hf'⟩ := exists_stable_pair_projector bB bH hW i₀ j
        (fun he => hi₀ (he.symm ▸ hj))
      refine ⟨f, hf, fun t => ?_⟩
      have hfE : f (E t) = if Sum.inr j ∈ t ∧ Sum.inr i₀ ∉ t then E t else 0 := hf' t
      rw [hfE]
      by_cases ht : Sum.inr j ∈ t ∧ Sum.inr i₀ ∉ t <;> simp [P, hj, ht]
    · obtain ⟨f, hf, hf'⟩ := exists_stable_pair_projector bB bH hW j j₀
        (fun he => hj (he.symm ▸ hj₀))
      refine ⟨f, hf, fun t => ?_⟩
      have hfE : f (E t) = if Sum.inr j₀ ∈ t ∧ Sum.inr j ∉ t then E t else 0 := hf' t
      rw [hfE]
      by_cases ht : Sum.inr j₀ ∈ t ∧ Sum.inr j ∉ t <;> simp [P, hj, ht]
  obtain ⟨f, hf, hf'⟩ := exists_stable_diagonal E W P Finset.univ (by
    intro j _
    obtain ⟨g, hg, hg'⟩ := hp j
    refine ⟨g, hg, fun t => ?_⟩
    rw [hg']
    by_cases ht : P j t
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht])
  refine ⟨f, hf, fun t => ?_⟩
  have he : (∀ j ∈ (Finset.univ : Finset η), P j t) ↔ (∀ j : η, Sum.inr j ∈ t ↔ j ∈ S) := by
    constructor
    · intro h j
      have hj' := h j (Finset.mem_univ _)
      by_cases hj : j ∈ S
      · have hm : Sum.inr j ∈ t ∧ Sum.inr i₀ ∉ t := by simpa only [P, ite_eq_left hj] using hj'
        exact ⟨fun _ => hj, fun _ => hm.1⟩
      · have hm : Sum.inr j₀ ∈ t ∧ Sum.inr j ∉ t := by simpa only [P, ite_eq_right hj] using hj'
        exact ⟨fun hf => (hm.2 hf).elim, fun hf => (hj hf).elim⟩
    · intro h j _
      by_cases hj : j ∈ S
      · simp only [P, ite_eq_left hj]
        exact ⟨(h j).2 hj, fun hi => hi₀ ((h i₀).1 hi)⟩
      · simp only [P, ite_eq_right hj]
        exact ⟨(h j₀).2 hj₀, fun hi => hj ((h j).1 hi)⟩
  rw [hf']
  by_cases ht : ∀ j : η, Sum.inr j ∈ t ↔ j ∈ S
  · rw [ite_eq_left (he.2 ht), ite_eq_left ht]
  · rw [ite_eq_right (fun h => ht (he.1 h)), ite_eq_right ht]

end exteriorPower
