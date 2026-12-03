module

public import BDdGLeanFormalization.PolynomialRank
public import BDdGLeanFormalization.RankGrowth
public import BDdGLeanFormalization.InvariantQuotient

/-!
# Generic ranks and apexes of polynomial subspace families
-/

open Module

namespace PolynomialRank

@[expose] public section

variable {K I σ m c : Type*} [Field K]

/-- A family may have its own generic admissible locus, even when a common coordinate
and column type is used for all labels. -/
structure Families (K I σ m c : Type*) [Field K] where
  matrix : I → Matrix m c (MvPolynomial σ K)
  admissible : I → Set (σ → K)
  generic_admissible : ∀ i, Generic (fun x => x ∈ admissible i)
  dim : I → ℕ
  finrank_piece : ∀ i, ∀ x ∈ admissible i, finrank K (colSpace (matrix i) x) = dim i

namespace Families

variable (F : Families K I σ m c) {S T : Type*}

/-- Restrict a tuple to the slots selected by `e`. -/
def pull (e : S → T) (x : T × σ → K) : S × σ → K := fun u => x (e u.1, u.2)

theorem generic_pull {P : (S × σ → K) → Prop} (h : Generic P) (e : S → T)
    (he : Function.Injective e) : Generic (fun x => P (pull e x)) :=
  h.rename (Prod.map e id) (he.prodMap Function.injective_id)

/-- The matrix of a configuration, with disjoint variables for every slot. -/
noncomputable def configMatrix (l : S → I) : Matrix m (S × c) (MvPolynomial (S × σ) K) :=
  Matrix.of fun a u => MvPolynomial.rename (fun k => (u.1, k)) (F.matrix (l u.1) a u.2)

/-- Sum of the configured subspaces at a specified tuple. -/
def spanAt (l : S → I) (x : S × σ → K) : Submodule K (m → K) :=
  ⨆ s, colSpace (F.matrix (l s)) (fun k => x (s, k))

theorem colSpace_configMatrix (l : S → I) (x : S × σ → K) :
    colSpace (F.configMatrix l) x = F.spanAt l x := by
  have hc (s : S) (j : c) :
      ((F.configMatrix l).map (MvPolynomial.eval x)).col (s, j) =
        ((F.matrix (l s)).map (MvPolynomial.eval (fun k => x (s, k)))).col j := by
    funext a
    exact MvPolynomial.eval_rename _ _ _
  apply le_antisymm
  · rw [colSpace, Submodule.span_le]
    rintro _ ⟨⟨s, j⟩, rfl⟩
    rw [hc]
    exact (le_iSup (fun a => colSpace (F.matrix (l a)) (fun k => x (a, k))) s)
      (Submodule.subset_span (Set.mem_range_self j))
  · apply iSup_le
    intro s
    rw [colSpace, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [← hc]
    exact Submodule.subset_span (Set.mem_range_self (s, j))

/-- Admissibility is imposed independently on each slot. -/
def ConfigAdmissible (l : S → I) (x : S × σ → K) :=
  ∀ s, (fun k => x (s, k)) ∈ F.admissible (l s)

theorem generic_configAdmissible [Fintype S] (l : S → I) :
    Generic (F.ConfigAdmissible l) := by
  apply Generic.forall_fintype
  intro s
  exact (F.generic_admissible (l s)).rename (Prod.mk s) (fun _ _ h => congrArg Prod.snd h)

variable [Fintype m] [Fintype c]

noncomputable def configRank [Fintype S] (l : S → I) : ℕ :=
  maxRank (F.configMatrix l)

theorem generic_configRank [Fintype S] (l : S → I) :
    Generic (fun x => finrank K (F.spanAt l x) = F.configRank l) := by
  refine (generic_maxRank (F.configMatrix l)).mono fun x hx => ?_
  rwa [← finrank_colSpace, F.colSpace_configMatrix] at hx

theorem finrank_spanAt_le [Fintype S] (l : S → I) (x : S × σ → K) :
    finrank K (F.spanAt l x) ≤ F.configRank l := by
  have h := rank_le_maxRank (F.configMatrix l) x
  rwa [← finrank_colSpace, F.colSpace_configMatrix] at h

omit [Fintype m] [Fintype c] in
theorem spanAt_pull_le (l : S → I) (l' : T → I) (e : S → T) (he : ∀ s, l s = l' (e s))
    (x : T × σ → K) : F.spanAt l (pull e x) ≤ F.spanAt l' x := by
  unfold spanAt
  refine iSup_le fun s => ?_
  simp only [pull, he s]
  exact le_iSup (fun t => colSpace (F.matrix (l' t)) (fun k => x (t, k))) (e s)

theorem configRank_mono [Infinite K] [Fintype S] [Fintype T] (l : S → I) (l' : T → I)
    (e : S → T) (he : Function.Injective e) (hl : ∀ s, l s = l' (e s)) :
    F.configRank l ≤ F.configRank l' := by
  obtain ⟨x, hx, hx'⟩ :=
    ((generic_pull (F.generic_configRank l) e he).and (F.generic_configRank l')).exists
  rw [← hx, ← hx']
  exact Submodule.finrank_mono (F.spanAt_pull_le l l' e hl x)

theorem configRank_congr [Infinite K] [Fintype S] [Fintype T] (l : S → I) (l' : T → I)
    (e : S ≃ T) (hl : ∀ s, l s = l' (e s)) :
    F.configRank l = F.configRank l' :=
  (F.configRank_mono l l' e e.injective hl).antisymm <|
    F.configRank_mono l' l e.symm e.symm.injective (fun t => by simpa using (hl (e.symm t)).symm)

/-- Add one new independently parameterized slot with the specified label. -/
def appendLabel (l : S → I) (i : I) : Option S → I := fun s => s.elim i l

omit [Fintype m] [Fintype c] in
theorem spanAt_append (l : S → I) (i : I) (x : Option S × σ → K) :
    F.spanAt (appendLabel l i) x =
      F.spanAt l (pull some x) ⊔ colSpace (F.matrix i) (fun k => x (none, k)) := by
  rw [spanAt, iSup_option, sup_comm]
  rfl

theorem generic_append_overlap [Fintype S] (l : S → I) (i : I) :
    Generic (fun x : Option S × σ → K =>
      finrank K ↥(F.spanAt l (pull some x) ⊓ colSpace (F.matrix i) (fun k => x (none, k))) =
        F.configRank l + F.dim i - F.configRank (appendLabel l i)) := by
  have h1 := generic_pull (F.generic_configRank l) some (Option.some_injective _)
  have h2 := F.generic_configRank (appendLabel l i)
  have h3 := (F.generic_admissible i).rename (fun k => ((none : Option S), k))
    (fun _ _ h => congrArg Prod.snd h)
  refine ((h1.and h2).and h3).mono fun x h => ?_
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  have hr := F.finrank_piece i (fun k => x (none, k)) hc
  have hf := Submodule.finrank_sup_add_finrank_inf_eq
    (F.spanAt l (pull some x)) (colSpace (F.matrix i) (fun k => x (none, k)))
  rw [← F.spanAt_append, ha, hb, hr] at hf
  omega

theorem generic_overlap_pull [Fintype S] (l : S → I) (i : I) (e : Option S → T)
    (he : Function.Injective e) :
    Generic (fun x : T × σ → K =>
      finrank K ↥(F.spanAt l (pull (e ∘ some) x) ⊓ colSpace (F.matrix i) (fun k => x (e none, k))) =
        F.configRank l + F.dim i - F.configRank (appendLabel l i)) :=
  generic_pull (F.generic_append_overlap l i) e he

/-- A label together with the number of one of its slots. -/
abbrev Slot (d : I → ℕ) := Σ i, Fin (d i)

def Slot.include {d e : I → ℕ} (h : d ≤ e) (u : Slot d) : Slot e :=
  ⟨u.1, Fin.castLE (h u.1) u.2⟩

private theorem slot_ext {d : I → ℕ} {u v : Slot d}
    (hi : u.1 = v.1) (hk : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨i, k⟩
  rcases v with ⟨j, l⟩
  dsimp at hi hk
  subst j
  have : k = l := Fin.ext hk
  subst l
  rfl

theorem Slot.include_injective {d e : I → ℕ} (h : d ≤ e) :
    Function.Injective (Slot.include h) := fun _ _ he =>
  slot_ext (congrArg (fun u : Slot e => u.1) he) (congrArg (fun u : Slot e => u.2.val) he)

section Counts

variable [DecidableEq I]

private def stepSlot (d : I → ℕ) (i : I) : Option (Slot d) → Slot (RankGrowth.step d i)
  | none => ⟨i, ⟨d i, by simp [RankGrowth.step]⟩⟩
  | some u => Slot.include (RankGrowth.le_step d i) u

private theorem stepSlot_bijective (d : I → ℕ) (i : I) :
    Function.Bijective (stepSlot d i) := by
  constructor
  · intro u v h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v =>
        have hv : i = v.1 := congrArg Sigma.fst h
        have hk : d i = v.2.val := congrArg (fun u => u.2.val) h
        have hb := v.2.isLt
        have hd : d i = d v.1 := congrArg d hv
        omega
    | some u =>
      cases v with
      | none =>
        have hu : u.1 = i := congrArg Sigma.fst h
        have hk : u.2.val = d i := congrArg (fun u => u.2.val) h
        have hb := u.2.isLt
        have hd : d u.1 = d i := congrArg d hu
        omega
      | some v =>
        congr 1
        exact Slot.include_injective (RankGrowth.le_step d i) h
  · rintro ⟨j, k⟩
    by_cases hk : k.val < d j
    · exact ⟨some ⟨j, ⟨k.val, hk⟩⟩, slot_ext rfl rfl⟩
    · have hbound := k.isLt
      have hji : j = i := by
        by_contra hj
        simp [RankGrowth.step, Pi.single_eq_of_ne hj] at hbound
        omega
      subst j
      have hke : k.val = d i := by
        simp [RankGrowth.step] at hbound
        omega
      exact ⟨none, slot_ext rfl hke.symm⟩

variable [Fintype I]

/-- Generic rank indexed by multiplicities. -/
noncomputable def rank (d : I → ℕ) : ℕ :=
  F.configRank (Sigma.fst : Slot d → I)

theorem configRank_step [Infinite K] (d : I → ℕ) (i : I) :
    F.configRank (appendLabel (Sigma.fst : Slot d → I) i) = F.rank (RankGrowth.step d i) := by
  apply F.configRank_congr _ _ (Equiv.ofBijective (stepSlot d i) (stepSlot_bijective d i))
  intro u
  cases u <;> rfl

theorem configRank_step_twice [Infinite K] (d : I → ℕ) (i j : I) :
    F.configRank (appendLabel (appendLabel (Sigma.fst : Slot d → I) i) j) =
      F.rank (RankGrowth.step (RankGrowth.step d i) j) := by
  rw [← F.configRank_step (RankGrowth.step d i) j]
  apply F.configRank_congr _ _ (Equiv.optionCongr (Equiv.ofBijective
    (stepSlot d i) (stepSlot_bijective d i)))
  intro u
  rcases u with _ | (_ | _) <;> rfl

omit [DecidableEq I] in
theorem rank_mono [Infinite K] : Monotone F.rank := by
  intro d e hde
  exact F.configRank_mono _ _ (Slot.include hde) (Slot.include_injective hde) (fun _ => rfl)

omit [DecidableEq I] [Fintype m] in
theorem rank_zero : F.rank 0 = 0 := by
  have : IsEmpty (Slot (0 : I → ℕ)) := ⟨fun u => Fin.elim0 u.2⟩
  unfold rank configRank maxRank
  have h (x : Slot (0 : I → ℕ) × σ → K) :
      ((F.configMatrix (Sigma.fst : Slot (0 : I → ℕ) → I)).map (MvPolynomial.eval x)).rank = 0 := by
    rw [← finrank_colSpace, colSpace_configMatrix, spanAt, iSup_of_empty, finrank_bot]
  apply le_antisymm _ (Nat.zero_le _)
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (h x).le)

theorem rank_step_le [Infinite K] (d : I → ℕ) (i : I) :
    F.rank (RankGrowth.step d i) ≤ F.rank d + F.dim i := by
  let l : Slot d → I := Sigma.fst
  have h1 := generic_pull (F.generic_configRank l) some (Option.some_injective _)
  have h2 := F.generic_configRank (appendLabel l i)
  have h3 := (F.generic_admissible i).rename (fun k => ((none : Option (Slot d)), k))
    (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨x, ⟨ha, hb⟩, hc⟩ := ((h1.and h2).and h3).exists
  rw [F.configRank_step] at hb
  change finrank K (F.spanAt l (pull some x)) = F.rank d at ha
  rw [← hb, F.spanAt_append, ← ha, ← F.finrank_piece i _ hc]
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

theorem overlap_mono [Infinite K] (j : I) :
    Monotone (RankGrowth.overlap F.rank j (F.dim j)) := by
  intro d e hde
  let f := Slot.include hde
  have hf : Function.Injective f := Slot.include_injective hde
  let g : Option (Slot d) → Option (Slot e) := Option.map f
  have hg : Function.Injective g := by
    intro u v h
    cases u with
    | none => cases v with
      | none => rfl
      | some b =>
        change none = some (f b) at h
        cases h
    | some a => cases v with
      | none =>
        change some (f a) = none at h
        cases h
      | some b => exact congrArg some (hf (Option.some.inj h))
  have h1 := F.generic_overlap_pull (Sigma.fst : Slot d → I) j g hg
  have h2 := F.generic_append_overlap (Sigma.fst : Slot e → I) j
  obtain ⟨x, h1, h2⟩ := (h1.and h2).exists
  rw [F.configRank_step d j] at h1
  rw [F.configRank_step e j] at h2
  change _ = RankGrowth.overlap F.rank j (F.dim j) d at h1
  change _ = RankGrowth.overlap F.rank j (F.dim j) e at h2
  rw [← h1, ← h2]
  have hsub := F.spanAt_pull_le (Sigma.fst : Slot d → I) (Sigma.fst : Slot e → I)
    f (fun _ => rfl) (pull some x)
  exact Submodule.finrank_mono (inf_le_inf_right _ hsub)

end Counts

/-- An action by linear equivalences whose inverse operators take each admissible family
image to an admissible image of the same family. A group-stable image set satisfies this. -/
def StableImages {G : Type*} (ρ : G → (m → K) ≃ₗ[K] (m → K)) : Prop :=
  ∀ g i x, x ∈ F.admissible i → ∃ y ∈ F.admissible i,
    (colSpace (F.matrix i) x).map (ρ g).symm.toLinearMap = colSpace (F.matrix i) y

/-- The intersection of all maximum-rank admissible spans of a configuration. -/
def apex [Fintype S] (l : S → I) : Submodule K (m → K) :=
  ⨅ x : {x : S × σ → K // F.ConfigAdmissible l x ∧
      finrank K (F.spanAt l x) = F.configRank l}, F.spanAt l x.val

omit [Fintype m] in
theorem apex_le [Fintype S] (l : S → I) {x : S × σ → K} (hA : F.ConfigAdmissible l x)
    (hr : finrank K (F.spanAt l x) = F.configRank l) :
    F.apex l ≤ F.spanAt l x := by
  unfold apex
  exact iInf_le (fun y : {y : S × σ → K // F.ConfigAdmissible l y ∧
    finrank K (F.spanAt l y) = F.configRank l} => F.spanAt l y.val) ⟨x, hA, hr⟩

theorem finrank_apex_le [Infinite K] [Fintype S] (l : S → I) :
    finrank K (F.apex l) ≤ F.configRank l := by
  obtain ⟨x, ha, hr⟩ := ((F.generic_configAdmissible l).and (F.generic_configRank l)).exists
  exact (Submodule.finrank_mono (F.apex_le l ha hr)).trans_eq hr

theorem le_apex_of_generic [Infinite K] [Fintype S] (l : S → I)
    (U : Submodule K (m → K)) (h : Generic (fun x => U ≤ F.spanAt l x)) :
    U ≤ F.apex l := by
  apply le_iInf
  intro x
  have hU := le_colSpace_of_generic (F.configMatrix l) U
    (h.mono fun y hy => by rwa [F.colSpace_configMatrix])
    (x := x.val) (by rw [← finrank_colSpace, F.colSpace_configMatrix]; exact x.property.2)
  rwa [F.colSpace_configMatrix] at hU

omit [Fintype m] in
theorem apex_stable {G : Type*} (ρ : G → (m → K) ≃ₗ[K] (m → K)) (hρ : F.StableImages ρ)
    [Fintype S] (l : S → I) :
    InvariantSubmodule.Stable (fun g => (ρ g).toLinearMap) (F.apex l) := by
  classical
  intro g v hv
  apply (Submodule.mem_iInf _).2
  rintro ⟨x, hadm, hr⟩
  choose y hy hEq using fun s => hρ g (l s) (fun k => x (s, k)) (hadm s)
  let z : S × σ → K := fun a => y a.1 a.2
  have hz : F.spanAt l z = (F.spanAt l x).map (ρ g).symm.toLinearMap := by
    simp only [spanAt, Submodule.map_iSup]
    exact iSup_congr fun s => (hEq s).symm
  have hmax : finrank K (F.spanAt l z) = F.configRank l := by
    rw [hz, (ρ g).symm.finrank_map_eq, hr]
  have hvz := F.apex_le l (x := z) hy hmax hv
  rw [hz, Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm] at hvz
  exact hvz

end Families

end

end PolynomialRank
