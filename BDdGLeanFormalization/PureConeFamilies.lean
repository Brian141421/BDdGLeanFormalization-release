module

public import BDdGLeanFormalization.PureConeInterpolation
public import BDdGLeanFormalization.GeneralDegree.PairedFrames
public import BDdGLeanFormalization.Rank.ExteriorSigns

/-! # Concrete ordinary and paired auxiliary cone families -/

open Module Set Set.powersetCard exteriorPower exteriorPower.Hyperplane PolynomialRank MvPolynomial
open BDD.GeneralDegree
open scoped Classical

namespace PureCone

@[expose] public section

variable {K H ι : Type*} [Field K] [AddCommGroup H] [Module K H]

def auxPlane {a : ℕ} (f : Fin (a+3) → H) (s : Bool) : Submodule K H :=
  Submodule.span K (range (f ∘ standardPairRows a s))

noncomputable def auxPiece {a : ℕ} (p : Bool) (f : Fin (a+3) → H) :
    Submodule K (⋀[K]^(a+2) H) :=
  wedgePiece (auxPlane (K := K) f false) (a+1) ⊔ wedgePiece (auxPlane (K := K) f p) (a+1)

theorem auxPlane_image {a : ℕ} (f : Fin (a+3) → H) (s : Bool) :
    auxPlane (K := K) f s = Submodule.span K (f '' (standardPairSupport a s : Set _)) := by
  rw [auxPlane, Set.range_comp, range_standardPairRows]

theorem auxPlane_dim {a : ℕ} (f : Fin (a+3) → H) (hf : LinearIndependent K f) (s : Bool) :
    finrank K (auxPlane (K := K) f s) = a+1 :=
  (finrank_span_eq_card (hf.comp _ (standardPairRows a s).injective)).trans (Fintype.card_fin _)

theorem auxPlane_inf_dim {a : ℕ} (f : Fin (a+3) → H) (hf : LinearIndependent K f) :
    finrank K ↥(auxPlane (K := K) f false ⊓ auxPlane (K := K) f true) = a := by
  classical
  let S := standardPairSupport a false
  let T := standardPairSupport a true
  let h := hf.linearIndepOn_id
  let I := h.extend (Set.subset_univ (Set.range f))
  let b := Basis.extend h
  let e : Fin (a+3) ↪ I := ⟨fun j => ⟨f j,h.subset_extend _ (mem_range_self j)⟩,
    fun _ _ eq => hf.injective (congrArg Subtype.val eq)⟩
  have he (j : Fin (a+3)) : b (e j) = f j := Basis.extend_apply_self h (e j)
  have hspan (s : Finset (Fin (a+3))) :
      coordinateSpan b (↑(s.map e) : Set I) = Submodule.span K (f '' (s : Set _)) := by
    rw [coordinateSpan, Finset.coe_map, Set.image_image]
    congr 1
    exact congrArg (fun w : Fin (a+3) → H => w '' (s : Set _)) (funext he)
  rw [auxPlane_image, auxPlane_image, ← hspan S, ← hspan T, coordinateSpan_inf, ← Finset.coe_inter,
    ← Finset.map_inter, finrank_coordinateSpan_finset, Finset.card_map]
  have hu : (S ∪ T).card = a+2 := by simp [S,T,standardPairSupport_union]
  have hs := standardPairSupport_card a false
  have ht := standardPairSupport_card a true
  have hi := Finset.card_union_add_card_inter S T
  change S.card = a+1 at hs
  change T.card = a+1 at ht
  omega

theorem auxPiece_dim [FiniteDimensional K H] {a : ℕ} (f : Fin (a+3) → H)
    (hf : LinearIndependent K f) (p : Bool) (_hn : a+3 ≤ finrank K H) :
    finrank K (auxPiece (K := K) p f) =
      if p then 2*(finrank K H-(a+1))-1 else finrank K H-(a+1) := by
  cases p
  · let U := wedgePiece (auxPlane (K := K) f false) (a+1)
    change finrank K ↥(U ⊔ U) = finrank K H-(a+1)
    rw [sup_idem]
    exact finrank_cone _ (auxPlane_dim f hf false)
  · have hu : (standardPairSupport a false ∪ standardPairSupport a true).card = a+2 := by
      simp [standardPairSupport_union]
    have hl : Fin.last (a+2) ∉ standardPairSupport a false ∪ standardPairSupport a true := by
      simp [standardPairSupport_union]
    have hp := paired_cone_of_frame f hf _ _ (standardPairSupport_card a false)
      (standardPairSupport_card a true) hu hl
    have hr := hp.2.2.2
    rw [hp.2.1] at hr
    change finrank K ↥(wedgePiece (Submodule.span K (f '' (standardPairSupport a false : Set _))) (a+1) ⊔
      wedgePiece (Submodule.span K (f '' (standardPairSupport a true : Set _))) (a+1)) + 1 =
      2*(finrank K H-(a+1)) at hr
    rw [← auxPlane_image, ← auxPlane_image] at hr
    change finrank K (auxPiece true f) + 1 = _ at hr
    change finrank K (auxPiece true f) = 2*(finrank K H-(a+1))-1
    exact Nat.eq_sub_of_add_eq hr

variable [FiniteDimensional K H] [Fintype ι] [LinearOrder ι]

/-- Both labels use the same padded frame. The ordinary label repeats one
support, while the paired label uses the two different supports. -/
noncomputable def auxPolynomial (b : Basis ι K H) (a : ℕ) (p : Bool) :
    Matrix (powersetCard ι (a+2)) (Σ _ : Bool, powersetCard (Fin (a+1)) (a+1) × ι)
      (MvPolynomial (Fin (a+3) × ι) K) :=
  let E := (b.exteriorPower (a+2)).equivFun
  Matrix.of fun i t =>
    rename (fun u : Fin (a+1) × ι => (standardPairRows a (p && t.1) u.1,u.2))
      (exteriorFrameMatrix b (E.toLinearMap.comp (wedgeRight (a+1) (b t.2.2))) (a+1) i t.2.1)

omit [FiniteDimensional K H] in
theorem auxPolynomial_space (b : Basis ι K H) (a : ℕ) (p : Bool)
    (x : Fin (a+3) × ι → K) :
    colSpace (auxPolynomial b a p) x =
      (auxPiece p (frameAt b x)).map (b.exteriorPower (a+2)).equivFun.toLinearMap := by
  let E := (b.exteriorPower (a+2)).equivFun
  let D (s : Bool) (j : ι) := exteriorFrameMatrix b
    (E.toLinearMap.comp (wedgeRight (a+1) (b j))) (a+1)
  let y (s : Bool) (u : Fin (a+1) × ι) := x (standardPairRows a (p && s) u.1,u.2)
  have hc (s : Bool) (j : ι) (t : powersetCard (Fin (a+1)) (a+1)) :
      ((auxPolynomial b a p).map (eval x)).col ⟨s,t,j⟩ = ((D s j).map (eval (y s))).col t :=
    funext fun i => eval_rename _ _ _
  have he : colSpace (auxPolynomial b a p) x = ⨆ s : Bool, ⨆ j : ι, colSpace (D s j) (y s) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨s,t,j⟩,rfl⟩
      rw [hc]
      exact Submodule.mem_iSup_of_mem s
        (Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨t,rfl⟩))
    · refine iSup_le fun s => iSup_le fun j => Submodule.span_le.mpr ?_
      rintro _ ⟨t,rfl⟩
      rw [← hc]
      exact Submodule.subset_span ⟨⟨s,t,j⟩,rfl⟩
  have hframe (s : Bool) : frameAt b (y s) = frameAt b x ∘ standardPairRows a (p && s) := rfl
  rw [he]
  have heach (s : Bool) : (⨆ j : ι, colSpace (D s j) (y s)) =
      (wedgePiece (auxPlane (K := K) (frameAt b x) (p && s)) (a+1)).map E.toLinearMap := by
    rw [wedgePiece_eq_iSup_wedgeRight b, Submodule.map_iSup]
    apply iSup_congr
    intro j
    change colSpace (exteriorFrameMatrix b _ _) _ = _
    rw [colSpace_exteriorFrameMatrix, ← powerPiece_eq_range, Submodule.map_comp, hframe]
    rfl
  simp_rw [heach]
  simp [iSup_bool_eq, auxPiece, Submodule.map_sup, E, sup_comm]

/-- Irreducibility for the full automorphism action, from the zero-fixed-space stabilizer. -/
theorem exterior_irreducible {d : ℕ} (hd : d ≤ finrank K H)
    (S : Submodule K (⋀[K]^d H))
    (hs : ∀ g : H ≃ₗ[K] H, S ≤ S.comap (exteriorPower.map d g.toLinearMap)) :
    S = ⊥ ∨ S = ⊤ := by
  classical
  let B := Fin 0 → K
  let e : H ≃ₗ[K] (B × H) := LinearEquiv.uniqueProd.symm
  let E : (⋀[K]^d H) ≃ₗ[K] (⋀[K]^d (B × H)) :=
    LinearEquiv.ofLinearMap (exteriorPower.map d e.toLinearMap)
      (exteriorPower.map d e.symm.toLinearMap)
      (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
      (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])
  by_cases htop : S = ⊤
  · exact Or.inr htop
  left
  let W := S.map E.toLinearMap
  have ht : W ≠ ⊤ := by
    intro hw
    apply htop
    have hh := congrArg (Submodule.comap E.toLinearMap) hw
    rwa [show W = S.map E.toLinearMap from rfl, Submodule.comap_map_eq_of_injective E.injective,
      Submodule.comap_top] at hh
  have hw : IsPointwiseStabilizerInvariant W := by
    intro g _ x hx
    obtain ⟨y,hy,rfl⟩ := hx
    let G := e.trans (g.trans e.symm)
    refine ⟨exteriorPower.map d G.toLinearMap y, hs G hy, ?_⟩
    change exteriorPower.map d e.toLinearMap (exteriorPower.map d G.toLinearMap y) =
      exteriorPower.map d g.toLinearMap (exteriorPower.map d e.toLinearMap y)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
      ← exteriorPower.map_comp]
    congr 2
    apply LinearMap.ext
    intro z
    exact e.apply_symm_apply _
  have hbot := (isGreatest_proper_stabilizerInvariant (B := B) hd).2 ⟨hw,ht⟩
  rw [stabilizerKernel_eq_bot_of_subsingleton] at hbot
  exact (Submodule.map_injective_of_injective E.injective) ((eq_bot_iff.mpr hbot).trans
    (Submodule.map_bot E.toLinearMap).symm)

variable [Infinite K]

noncomputable def auxFamilies (b : Basis ι K H) (a : ℕ) (ha : a+3 ≤ finrank K H) :
    Families K Bool (Fin (a+3) × ι) (powersetCard ι (a+2))
      (Σ _ : Bool, powersetCard (Fin (a+1)) (a+1) × ι) where
  matrix := auxPolynomial b a
  admissible _ := {x | LinearIndependent K (frameAt b x)}
  generic_admissible _ :=
    (generic_independent_projection b b LinearMap.id Function.surjective_id
      (by rwa [← finrank_eq_card_basis b] : a+3 ≤ Fintype.card ι)).mono (fun _ hx => hx)
  dim p := if p then 2*(finrank K H-(a+1))-1 else finrank K H-(a+1)
  finrank_piece p x hx := by
    rw [auxPolynomial_space, LinearEquiv.finrank_map_eq]
    exact auxPiece_dim _ hx p ha

theorem auxFamilies_stable (b : Basis ι K H) (a : ℕ) (ha : a+3 ≤ finrank K H) :
    (auxFamilies b a ha).StableImages (fun g : H ≃ₗ[K] H =>
      (b.exteriorPower (a+2)).equivFun.symm.trans
        ((mapEquiv (a+2) g).trans (b.exteriorPower (a+2)).equivFun)) := by
  intro g p x hx
  obtain ⟨y,hy⟩ := frameAt_surjective b (a+3) (g.symm ∘ frameAt b x)
  have hy' : g ∘ frameAt b y = frameAt b x := by
    rw [hy]
    funext j
    exact g.apply_symm_apply _
  let E := (b.exteriorPower (a+2)).equivFun
  let G := E.symm.trans ((mapEquiv (a+2) g).trans E)
  have hg : G.toLinearMap.comp E.toLinearMap = E.toLinearMap.comp (exteriorPower.map (a+2) g.toLinearMap) := by
    apply LinearMap.ext
    intro z
    change E (mapEquiv (a+2) g (E.symm (E z))) = _
    rw [E.symm_apply_apply]
    rfl
  refine ⟨y, ?_, (Submodule.map_symm_eq_iff G).mpr ?_⟩
  · change LinearIndependent K (frameAt b y)
    rw [hy]
    exact hx.map' g.symm.toLinearMap g.symm.ker
  · change (colSpace (auxPolynomial b a p) y).map G.toLinearMap = colSpace (auxPolynomial b a p) x
    rw [auxPolynomial_space, auxPolynomial_space, ← Submodule.map_comp, hg, Submodule.map_comp]
    congr 1
    simp only [auxPiece, Submodule.map_sup, RankCertificate.map_wedgePiece_equiv]
    have he (s : Bool) : (auxPlane (K := K) (frameAt b y) s).map g.toLinearMap =
        auxPlane (K := K) (frameAt b x) s := by
      rw [auxPlane, Submodule.map_span, ← Set.range_comp, ← Function.comp_assoc]
      change Submodule.span K (range ((g ∘ frameAt b y) ∘ standardPairRows a s)) = _
      rw [hy']
      rfl
    rw [he,he]

set_option maxHeartbeats 700000 in
/-- The sharp arithmetic cutoffs certify the actual right cone and flag system. -/
theorem auxiliary_of_sharp {q h : ℕ} (hq : 4 ≤ q) (hh : 3 ≤ h)
    (hs : Sharp q h) : AuxiliaryIndependent K q h := by
  classical
  obtain ⟨a,rfl⟩ : ∃ a, q = a+3 := ⟨q-3, by omega⟩
  let n := a+3+h-1
  let H := ExteriorSquare.Coord K n
  let b := Pi.basisFun K (Fin n)
  have hN : finrank K H = n := ExteriorSquare.finrank_coord K n
  have hav : a+3 ≤ finrank K H := by rw [hN]; dsimp [n]; omega
  let F := auxFamilies b a hav
  let E := (b.exteriorPower (a+2)).equivFun
  let ρ (g : H ≃ₗ[K] H) := E.symm.trans ((mapEquiv (a+2) g).trans E)
  have hρ : F.StableImages ρ := auxFamilies_stable b a hav
  have hD (p : Bool) : F.Detects ρ p (rightDim (a+3) h) := by
    have hn : finrank K ((powersetCard (Fin n) (a+2)) → K) = rightDim (a+3) h := by
      rw [← E.finrank_eq, exteriorPower.finrank_eq, hN]
      rfl
    rw [← hn]
    apply F.detects_of_irreducible
    intro A hA
    let S := A.comap E.toLinearMap
    have hS (g : H ≃ₗ[K] H) : S ≤ S.comap (exteriorPower.map (a+2) g.toLinearMap) := by
      intro x hx
      have he := hA g (show E x ∈ A from hx)
      change E (mapEquiv (a+2) g (E.symm (E x))) ∈ A at he
      rw [E.symm_apply_apply] at he
      exact he
    have hd : a+2 ≤ finrank K H := by omega
    have he := exterior_irreducible hd S hS
    have hm := Submodule.map_comap_eq_of_surjective E.surjective A
    change S.map E.toLinearMap = A at hm
    rcases he with he | he
    · left
      rw [← hm, he, Submodule.map_bot]
    · right
      rw [← hm, he, Submodule.map_top, LinearEquiv.range]
  let m := pairCount (a+3) h
  let c := outsideCount (a+3) h
  let P := maxPiece (a+3) h
  let d₀ : Bool → ℕ := Pi.single true m
  let d : Bool → ℕ := d₀ + Pi.single false c
  have hfalse : F.dim false = h+1 := by
    change finrank K H-(a+1) = h+1
    rw [hN]
    dsimp [n]
    omega
  have htrue : F.dim true = 2*h+1 := by
    change 2*(finrank K H-(a+1))-1 = 2*h+1
    rw [hN]
    dsimp [n]
    omega
  have hP : h+1 ≤ P := by unfold P maxPiece; split <;> omega
  have hP' (hm : m ≠ 0) : P = 2*h+1 := ite_eq_right hm
  have hprefix : m*(2*h+1) ≤ F.rank d₀ := by
    by_cases hm : m = 0
    · simp [hm]
    have hcut := hs.1 hm
    change m*(2*h+1)-(2*h+1)+P*(2*h) < _ at hcut
    have he := F.certified_extension ρ hρ true (hD true) 0 Set.univ
      (by simp) (by rw [htrue]; omega)
      (by intro i hi; exact False.elim ((Nat.lt_irrefl 0) hi))
      (by intro i _; cases i; exact hfalse.trans_le hP; exact htrue.trans_le (hP' hm).ge)
      (Nat.zero_le _) (Nat.pos_of_ne_zero hm) (P := P) (by
        rw [htrue]
        have he : m*(2*h+1)-(2*h+1) = (m-1)*(2*h+1) := by rw [Nat.sub_mul, one_mul]
        rw [he] at hcut
        simpa using hcut)
    simpa [htrue,d₀] using he
  have hfull : projectedBudget (a+3) h ≤ F.rank d := by
    by_cases hc : c = 0
    · simpa [d,c,hc,projectedBudget,m] using hprefix
    have hcut := hs.2 hc
    change m*(2*h+1)+c*(h+1)-(h+1)+P*h < _ at hcut
    let J : Set Bool := {p | p = false ∨ m ≠ 0}
    have he := F.certified_extension ρ hρ false (hD false) d₀ J
      (Or.inl rfl) (by rw [hfalse]; omega)
      (by intro i hi; cases i
          · exact Or.inl rfl
          · exact Or.inr (Nat.ne_of_gt (by simpa [d₀] using hi)))
      (by intro i hi; cases i
          · rwa [hfalse]
          · exact htrue.trans_le (hP' (hi.resolve_left (by decide))).ge)
      hprefix (Nat.pos_of_ne_zero hc) (P := P) (by
        rw [hfalse]
        have he : m*(2*h+1)+c*(h+1)-(h+1) = m*(2*h+1)+(c-1)*(h+1) := by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_assoc (by
            exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc))]
        rw [he] at hcut
        simpa using hcut)
    simpa [projectedBudget,m,c,d,hfalse] using he
  let S := PolynomialRank.Families.Slot d
  obtain ⟨x,hx,hr⟩ := ((F.generic_configAdmissible (Sigma.fst : S → Bool)).and
    (F.generic_configRank (Sigma.fst : S → Bool))).exists
  let f (s : S) := frameAt b (fun j => x (s,j))
  have hi (s : S) : LinearIndependent K (f s) := hx s
  have hc : d false = c := by simp [d,d₀]
  have hm : d true = m := by simp [d,d₀]
  let fa (i : Fin c) := f ⟨false,Fin.cast hc.symm i⟩
  let fp (i : Fin m) := f ⟨true,Fin.cast hm.symm i⟩
  let A (i : Fin c) := auxPlane (K := K) (fa i) false
  let X (i : Fin m) := auxPlane (K := K) (fp i) false
  let Y (i : Fin m) := auxPlane (K := K) (fp i) true
  have hspace : F.spanAt (Sigma.fst : S → Bool) x =
      ((⨆ i, wedgePiece (A i) (a+1)) ⊔
        (⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1))).map E.toLinearMap := by
    change (⨆ s : S, colSpace (auxPolynomial b a s.1) (fun j => x (s,j))) = _
    simp_rw [auxPolynomial_space]
    rw [← Submodule.map_iSup, iSup_sigma, iSup_bool_eq]
    congr 1
    have hA : (⨆ j : Fin (d false), auxPiece (K := K) false (f ⟨false,j⟩)) =
        ⨆ i, wedgePiece (A i) (a+1) := by
      rw [← (finCongr hc.symm).surjective.iSup_comp]
      apply iSup_congr
      intro i
      change wedgePiece (A i) (a+1) ⊔ wedgePiece (A i) (a+1) = _
      exact sup_idem _
    have hB : (⨆ j : Fin (d true), auxPiece (K := K) true (f ⟨true,j⟩)) =
        ⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1) := by
      rw [← (finCongr hm.symm).surjective.iSup_comp]
      rfl
    rw [hA,hB, sup_comm]
  rw [hspace, LinearEquiv.finrank_map_eq] at hr
  have hAr (i : Fin c) : finrank K (wedgePiece (A i) (a+1)) = h+1 := by
    rw [finrank_cone _ (auxPlane_dim _ (hi _) false), hN]
    dsimp [n]
    omega
  have hPr (i : Fin m) : finrank K ↥(wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1)) = 2*h+1 := by
    have he := auxPiece_dim (fp i) (hi _) true hav
    change finrank K ↥(wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1)) =
      2*(finrank K H-(a+1))-1 at he
    rw [hN] at he
    have hsub : n-(a+1) = h+1 := by dsimp [n]; omega
    rw [hsub] at he
    exact he.trans (by omega)
  have hle : finrank K ↥(⨆ i, wedgePiece (A i) (a+1)) ≤ c*(h+1) :=
    finrank_iSup_fin_le _ (fun i => (hAr i).le)
  have hle' : finrank K ↥(⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1)) ≤
      m*(2*h+1) := finrank_iSup_fin_le _ (fun i => (hPr i).le)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (⨆ i, wedgePiece (A i) (a+1)) (⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1))
  have hEq : finrank K ↥((⨆ i, wedgePiece (A i) (a+1)) ⊔
      (⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1))) = projectedBudget (a+3) h := by
    change projectedBudget (a+3) h ≤ F.configRank (Sigma.fst : S → Bool) at hfull
    apply le_antisymm _ (hfull.trans_eq hr.symm)
    have hp : projectedBudget (a+3) h = m*(2*h+1)+c*(h+1) := rfl
    calc
      _ ≤ _ := (Nat.le_add_right _ _).trans_eq hsup
      _ ≤ c*(h+1)+m*(2*h+1) := Nat.add_le_add hle hle'
      _ = _ := (Nat.add_comm _ _).trans hp.symm
  refine ⟨A,X,Y,fun i => auxPlane_dim _ (hi _) false,
    fun i => ⟨auxPlane_dim _ (hi _) false, auxPlane_dim _ (hi _) true,
      auxPlane_inf_dim _ (hi _)⟩, ?_⟩
  have he (W : Submodule K H) : cone (a+3-1) W = wedgePiece W (a+1) :=
    degreeFiltration_succ W (a+1)
  have hspaces : ((⨆ i, cone (a+3-1) (A i)) ⊔
      (⨆ i, cone (a+3-1) (X i) ⊔ cone (a+3-1) (Y i))) =
      ((⨆ i, wedgePiece (A i) (a+1)) ⊔
        (⨆ i, wedgePiece (X i) (a+1) ⊔ wedgePiece (Y i) (a+1))) :=
    congrArg₂ (· ⊔ ·) (iSup_congr fun i => he (A i))
      (iSup_congr fun i => congrArg₂ (· ⊔ ·) (he (X i)) (he (Y i)))
  exact (congrArg (fun S : Submodule K (⋀[K]^(a+2) H) => finrank K S) hspaces).trans hEq

end
end PureCone
