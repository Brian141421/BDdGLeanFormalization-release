module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ProxyPrefix
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.EnhancedStability
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.RetainedPeel
import Mathlib.Tactic

open Module exteriorPower exteriorPower.Hyperplane

namespace BDD.GeneralDegree.CubicAlternative

open Multiway ExteriorOrbit UnitTransfer

@[expose] public section

universe u
variable {K H : Type u} [Field K] [Infinite K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- A realized background fixed by every automorphism fixing its support
can be frozen while adding independent cofactor slots. -/
theorem cubic_extend_supported_background (Q : Submodule K (⋀[K]^3 H))
    (L : Submodule K H)
    (stable : ∀ g : H ≃ₗ[K] H, (∀ x ∈ L, g x = x) →
      Q.map (exteriorPower.map 3 g.toLinearMap) ≤ Q)
    (hn : 6 ≤ finrank K H) (hL : finrank K L + 4 ≤ finrank K H)
    {a c b R : ℕ} (prefixRank : CubicMixedRank Q a c 0 R)
    (dimQ : finrank K Q ≤ R)
    (cut : b = 0 ∨ R+(b-1)*4+(3*finrank K H-8)*3 < (finrank K H).choose 3) :
    CubicMixedRank Q a c b (R+4*b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using prefixRank
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl L
  let e := (L.prodEquivOfIsCompl W hW).symm
  let Q' := Q.map (exteriorPower.map 3 e.toLinearMap)
  have he : finrank K (L × W) = finrank K H := e.finrank_eq.symm
  have hWdim : 4 ≤ finrank K W := by
    rw [Module.finrank_prod] at he
    omega
  have hdimQ' : finrank K Q' = finrank K Q := (extEquiv 3 e).finrank_map_eq Q
  have hcut := cut.resolve_left hb
  have hproper : Q' ≠ ⊤ := by
    intro ht
    rw [ht,finrank_top,exteriorPower.finrank_eq,he] at hdimQ'
    omega
  have hstable : InvariantSubmodule.Stable (pointwiseAction K L W 3) Q' := by
    apply (stable_pointwiseAction_iff _).mpr
    intro g hg
    let f := (e.trans g).trans e.symm
    have hf (x : H) (hx : x ∈ L) : f x = x := by
      let z : L := ⟨x,hx⟩
      have hcoord : e x = (z,0) := by
        apply e.symm.injective
        rw [e.symm_apply_apply]
        change x = (L.prodEquivOfIsCompl W hW) (z,0)
        simp [z,Submodule.coe_prodEquivOfIsCompl']
      change e.symm (g (e x)) = x
      rw [hcoord,hg z,← hcoord,e.symm_apply_apply]
    have hm := Submodule.map_mono (f := exteriorPower.map 3 e.toLinearMap) (stable f hf)
    have hcomp : e.toLinearMap.comp f.toLinearMap = g.toLinearMap.comp e.toLinearMap := by
      apply LinearMap.ext
      intro x
      exact e.apply_symm_apply _
    apply (Submodule.map_le_iff_le_comap).mp
    rwa [← Submodule.map_comp,← exteriorPower.map_comp,hcomp,exteriorPower.map_comp,
      Submodule.map_comp] at hm
  have hr := cubic_fixed_background_extension Q' hstable hproper
    (by rwa [he]) hWdim (prefixRank.map_equiv e) (b := b) (Or.inr (by rwa [he]))
  have hback : Q'.map (exteriorPower.map 3 e.symm.toLinearMap) = Q :=
    (Submodule.map_symm_eq_iff (extEquiv 3 e)).mpr rfl
  simpa only [hback] using hr.map_equiv e.symm

/-- Freezing the sum of the realized supports preserves each entire marked
slot. The dimension test uses the sum of support dimensions. -/
theorem cubic_extend_supported_family {J : Type*} [Fintype J]
    (Q : J → Submodule K (⋀[K]^3 H)) (supports : J → Submodule K H)
    (stable : ∀ j (g : H ≃ₗ[K] H), (∀ x ∈ supports j, g x = x) →
      (Q j).map (exteriorPower.map 3 g.toLinearMap) ≤ Q j)
    (hn : 6 ≤ finrank K H) (hL : (∑ j, finrank K (supports j)) + 4 ≤ finrank K H)
    {a c b : ℕ} (prefixRank : CubicOrbitRank Q a c 0
      ((∑ j, finrank K (Q j)) + ordinaryCubicNominal (finrank K H) a c 0))
    (cut : b = 0 ∨ (∑ j, finrank K (Q j)) + ordinaryCubicNominal (finrank K H) a c 0 +
      (b-1)*4+(3*finrank K H-8)*3 < (finrank K H).choose 3) :
    CubicOrbitRank Q a c b ((∑ j, finrank K (Q j)) + ordinaryCubicNominal (finrank K H) a c b) := by
  classical
  obtain ⟨g,hg⟩ := prefixRank
  let S (j : J) := (supports j).map (g j).toLinearMap
  let L := ⨆ j, S j
  have hL' := finrank_sup_iSup_le (⊥ : Submodule K H) S
  rw [bot_sup_eq,finrank_bot,zero_add] at hL'
  simp_rw [show ∀ j, finrank K (S j) = finrank K (supports j) from
    fun j => (g j).finrank_map_eq (supports j)] at hL'
  have hst (f : H ≃ₗ[K] H) (hf : ∀ x ∈ L, f x = x) :
      (orbitSum Q g).map (exteriorPower.map 3 f.toLinearMap) ≤ orbitSum Q g := by
    change (⨆ j, (Q j).map (exteriorPower.map 3 (g j).toLinearMap)).map _ ≤ ⨆ j, _
    rw [Submodule.map_iSup]
    apply iSup_le
    intro j
    let v := ((g j).trans f).trans (g j).symm
    have hv (x : H) (hx : x ∈ supports j) : v x = x := by
      have hx' : g j x ∈ L := (le_iSup S j) (Submodule.mem_map_of_mem hx)
      change (g j).symm (f (g j x)) = x
      rw [hf _ hx',(g j).symm_apply_apply]
    have hm := Submodule.map_mono (f := exteriorPower.map 3 (g j).toLinearMap) (stable j v hv)
    have hcomp : (g j).toLinearMap.comp v.toLinearMap = f.toLinearMap.comp (g j).toLinearMap := by
      apply LinearMap.ext
      intro x
      exact (g j).apply_symm_apply _
    rw [← Submodule.map_comp,← exteriorPower.map_comp,hcomp,exteriorPower.map_comp,
      Submodule.map_comp] at hm
    exact hm.trans (le_iSup (fun j => (Q j).map (exteriorPower.map 3 (g j).toLinearMap)) j)
  have hdim := finrank_sup_iSup_le (⊥ : Submodule K (⋀[K]^3 H))
    (fun j => (Q j).map (exteriorPower.map 3 (g j).toLinearMap))
  rw [bot_sup_eq,finrank_bot,zero_add] at hdim
  have hdimMap (j : J) : finrank K ((Q j).map (exteriorPower.map 3 (g j).toLinearMap)) =
      finrank K (Q j) := (extEquiv 3 (g j)).finrank_map_eq (Q j)
  simp_rw [hdimMap] at hdim
  change finrank K L ≤ _ at hL'
  refine ⟨g,?_⟩
  have hr := cubic_extend_supported_background _ L hst hn (by omega) hg
    (hdim.trans (Nat.le_add_right _ _)) cut
  simpa only [ordinaryCubicNominal,Nat.mul_zero,Nat.add_zero,add_assoc] using hr

/-- The canonical forward enhancement transported into the cubic ambient
space. One ambient equivalence carries the whole ordered group. -/
noncomputable def forwardCubicSpace {s : ℕ} (hs : 1 ≤ s) (hsn : 3*s ≤ finrank K H) :
    Submodule K (⋀[K]^3 H) :=
  let m := finrank K H-3*s
  let V := (Ax s → K) × (Fin s → K)
  let W := Fin m → K
  let e : (V × W) ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ (by
    simp [V,W,m,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Ax]
    omega)
  let P := (PairFamily.forward (K := K) hs).enhancement
    (forwardDirections (show s ≤ s+m by omega))
  (P.map (exteriorPower.map 3 (motionSupportEquiv K (Ax s → K) s m).toLinearMap)).map
    (exteriorPower.map 3 e.toLinearMap)

omit [Infinite K] in
/-- Realize a forward enhanced group in a cubic ambient space. The
support includes its independent motion axes as well as its pair bases. -/
theorem forward_enhanced_supported_proxy {s : ℕ} (hs : 1 ≤ s)
    (hsn : 3*s ≤ finrank K H) :
    let Q := forwardCubicSpace (K := K) (H := H) hs hsn
    ∃ L : Submodule K H,
      finrank K Q = s*(finrank K H-2)+loss s ∧ finrank K L = 3*s ∧
      (∀ g : H ≃ₗ[K] H, (∀ x ∈ L, g x = x) →
        Q.map (exteriorPower.map 3 g.toLinearMap) ≤ Q) ∧
      ∀ w : Fin s → Fin 3 → H,
        LinearIndependent K (fun z : Σ _ : Fin s, Fin 3 => w z.1 z.2) →
        ∃ g : H ≃ₗ[K] H, Q.map (exteriorPower.map 3 g.toLinearMap) ≤
          ⨆ i, wedgePiece (Submodule.span K (Set.range (w i))) 2 := by
  let m := finrank K H-3*s
  let V := (Ax s → K) × (Fin s → K)
  let W := Fin m → K
  let hsm : s ≤ s+m := by omega
  let U := (Ax s → K) × (Fin (s+m) → K)
  let P := (PairFamily.forward (K := K) hs).enhancement (forwardDirections hsm)
  have hV : finrank K V = 3*s := by
    simp [V,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Ax]
    omega
  have hdim : finrank K (V × W) = finrank K H := by
    rw [Module.finrank_prod,hV,show finrank K W = m by simp [W]]
    dsimp [m]
    omega
  let e : (V × W) ≃ₗ[K] H := LinearEquiv.ofFinrankEq _ _ hdim
  let e0 : U ≃ₗ[K] (V × W) := motionSupportEquiv K (Ax s → K) s m
  let Q0 := P.map (exteriorPower.map 3 e0.toLinearMap)
  let Q := Q0.map (exteriorPower.map 3 e.toLinearMap)
  let L := LinearMap.range (e.toLinearMap.comp (LinearMap.inl K V W))
  change ∃ L : Submodule K H, finrank K Q = _ ∧ _
  refine ⟨L,?_,?_,?_,?_⟩
  · have hn : (s*2-2)+(s+m) = finrank K H-2 := by dsimp [m]; omega
    change finrank K ↥(Q0.map (extEquiv 3 e).toLinearMap) = _
    rw [(extEquiv 3 e).finrank_map_eq]
    change finrank K ↥(P.map (extEquiv 3 e0).toLinearMap) = _
    rw [(extEquiv 3 e0).finrank_map_eq]
    have hr := (PairFamily.forward (K := K) hs).enhancement_rank _
      (forwardDirections_injective (K := K) hsm)
    change finrank K P = s*((s*2-2)+(s+m))+loss s at hr
    rwa [hn] at hr
  · have hinj : Function.Injective (e.toLinearMap.comp (LinearMap.inl K V W)) :=
      fun x y h => congrArg Prod.fst (e.injective h)
    change finrank K (LinearMap.range (e.toLinearMap.comp (LinearMap.inl K V W))) = _
    rwa [LinearMap.finrank_range_of_inj hinj]
  · intro g hg
    let u := (e.trans g).trans e.symm
    have hu (v : V) : u (v,0) = (v,0) := by
      have hv : e (v,0) ∈ L := ⟨v,rfl⟩
      change e.symm (g (e (v,0))) = (v,0)
      rw [hg _ hv,e.symm_apply_apply]
    have hQ0 : Q0.map (exteriorPower.map 3 u.toLinearMap) ≤ Q0 :=
      (Submodule.map_le_iff_le_comap).mpr
        ((stable_pointwiseAction_iff Q0).mp (forward_enhancement_stable (K := K) hs) u hu)
    have he : e.toLinearMap.comp u.toLinearMap = g.toLinearMap.comp e.toLinearMap :=
      LinearMap.ext fun _ => e.apply_symm_apply _
    have hm := Submodule.map_mono (f := exteriorPower.map 3 e.toLinearMap) hQ0
    rwa [← Submodule.map_comp,← exteriorPower.map_comp,he,exteriorPower.map_comp,Submodule.map_comp] at hm
  · intro w hw
    let f := e0.trans e
    obtain ⟨g,hg⟩ := forward_enhanced_in_proxy_tangents hs hsm f w hw
    let u := f.symm.trans g
    refine ⟨u,?_⟩
    have hu : (u.toLinearMap.comp e.toLinearMap).comp e0.toLinearMap = g.toLinearMap := by
      apply LinearMap.ext
      intro x
      change g (f.symm (f x)) = g x
      rw [f.symm_apply_apply]
    change ((P.map (exteriorPower.map 3 e0.toLinearMap)).map
      (exteriorPower.map 3 e.toLinearMap)).map (exteriorPower.map 3 u.toLinearMap) ≤ _
    rw [← Submodule.map_comp,← Submodule.map_comp,← exteriorPower.map_comp,
      ← exteriorPower.map_comp,hu]
    exact hg

/-- Realize a family of forward enhanced groups with a shared independent
ordinary prefix and complete the frozen cofactor continuation. -/
theorem forward_frozen_prefix_of_prefix
    {J : Type*} [Fintype J] {n a c b : ℕ} (hn : 10 ≤ n) (s : J → ℕ)
    (hs : ∀ j, 1 ≤ s j) (hsn : ∀ j, 3*s j ≤ n)
    (hL : (∑ j : J, 3*s j)+4 ≤ n)
    (hp : OrdinaryCubicIndependent K n (a+(∑ j : J, s j)) c 0)
    (cut : b = 0 ∨ (∑ j : J, (s j * (n-2) + loss (s j))) + ordinaryCubicNominal n a c 0 +
      (b-1)*4+(3*n-8)*3 < n.choose 3) :
    CubicOrbitRank (G := J)
      (fun j : J => forwardCubicSpace (K := K) (H := Fin n → K) (hs j)
        (by simpa using hsn j))
      a c b ((∑ j : J, (s j * (n-2) + loss (s j))) + ordinaryCubicNominal n a c b) := by
  classical
  let V := Fin n → K
  have hV : finrank K V = n := by simp [V]
  let Q (j : J) := forwardCubicSpace (K := K) (H := V) (hs j) (by rw [hV]; exact hsn j)
  change CubicOrbitRank Q a c b _
  choose L hQ hdim hStable hPlace using fun j =>
    forward_enhanced_supported_proxy (K := K) (H := V) (hs j) (by rw [hV]; exact hsn j)
  have hQdim (j : J) : finrank K (Q j) = (s j)*(n-2)+loss (s j) := by
    simpa only [Q,hV] using hQ j
  let pick : (Σ j, Fin (s j)) ↪ Fin (∑ j : J, s j) :=
    ((Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_sigma]))).toEmbedding
  have hpre : CubicOrbitRank Q a c 0
      ((∑ j : J, finrank K (Q j)) + ordinaryCubicNominal (finrank K V) a c 0) :=
    cubic_prefix_replacing_proxy_family (by omega) s pick (fun j => by rw [hV]; exact hsn j) Q
      (by rw [hV]; exact hp) hPlace
  have he := cubic_extend_supported_family Q L hStable (by omega)
    (by simpa only [hdim,hV] using hL) hpre
    (by simpa only [hQdim,hV] using cut)
  simpa only [hQdim,hV] using he

theorem forward_frozen_prefix_of_computations [CharZero K] (hc : BDD.Computations.ComputeOK)
    {J : Type*} [Fintype J] {n a c b : ℕ} (hn : 10 ≤ n) (s : J → ℕ)
    (hs : ∀ j, 1 ≤ s j) (hsn : ∀ j, 3*s j ≤ n)
    (hL : (∑ j : J, 3*s j)+4 ≤ n)
    (hproxy : (a+(∑ j : J, s j)+c)*(3*n-8) ≤ n.choose 3)
    (cut : b = 0 ∨ (∑ j : J, (s j * (n-2) + loss (s j))) + ordinaryCubicNominal n a c 0 +
      (b-1)*4+(3*n-8)*3 < n.choose 3) :
    CubicOrbitRank (G := J)
      (fun j : J => forwardCubicSpace (K := K) (H := Fin n → K) (hs j)
        (by simpa using hsn j))
      a c b ((∑ j : J, (s j * (n-2) + loss (s j))) + ordinaryCubicNominal n a c b) := by
  exact forward_frozen_prefix_of_prefix hn s hs hsn hL
    (ordinary_cubic_prefix_of_computations (K := K) hc hn hproxy (b := 0) (Or.inl rfl)) cut

/-- Tangent groups supported on disjoint coordinate blocks give a jointly
independent frozen background. The complementary ordinary prefix extends
from its own ambient space by the cubic coefficient-space argument. -/
theorem separated_tangent_frozen_prefix {B : Type u} [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] {ι J : Type*} [Fintype ι] [Fintype J] {I : J → Type*}
    (basis : Basis ι K B) (supports : J → Set ι)
    (disjoint : Pairwise fun i j => Disjoint (supports i) (supports j))
    (planes : ∀ j, I j → Submodule K B)
    (contained : ∀ j i, planes j i ≤ coordinateSpan basis (supports j))
    (hn : 6 ≤ finrank K H) {a c b : ℕ}
    (ordinary : CubicMixedRank (⊥ : Submodule K (⋀[K]^3 H)) a c 0
      (ordinaryCubicNominal (finrank K H) a c 0))
    (cut : b = 0 ∨
      (∑ j, finrank K (cubicGroup (H := H) (planes j))) +
        ordinaryCubicNominal (finrank K (B × H)) a c 0 +
        (b-1)*4+(3*finrank K (B × H)-8)*3 < (finrank K (B × H)).choose 3) :
    CubicOrbitRank (fun j => cubicGroup (H := H) (planes j)) a c b
      ((∑ j, finrank K (cubicGroup (H := H) (planes j))) +
        ordinaryCubicNominal (finrank K (B × H)) a c b) := by
  classical
  let Q (j : J) := cubicGroup (H := H) (planes j)
  let coord := basis.prod (finBasis K H)
  let mark (j : J) : Set (ι ⊕ Fin (finrank K H)) := Sum.inl '' supports j
  let order := Fintype.equivFin (ι ⊕ Fin (finrank K H))
  let : LinearOrder (ι ⊕ Fin (finrank K H)) := LinearOrder.lift' order order.injective
  have hs : Pairwise fun i j => Disjoint (mark i) (mark j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp (disjoint hij) hx ((Sum.inl.inj he) ▸ hy)
  have he (j : J) : (coordinateSpan basis (supports j)).map (LinearMap.inl K B H) =
      coordinateSpan coord (mark j) := by
    simp only [coordinateSpan,Submodule.map_span,mark,Set.image_image]
    congr 2
    funext x
    exact (Basis.prod_apply basis (finBasis K H) (.inl x)).symm
  have hi : iSupIndep Q := by
    apply independent_of_exterior_thresholds coord mark hs 3 (fun _ => 2)
      (fun _ _ _ => by decide)
    intro j
    rw [degreeFiltration_succ]
    exact iSup_le fun i => wedge_cubic_mono (he j ▸ Submodule.map_mono (contained j i))
  have hsum : (⨆ j, Q j) = cubicGroup (H := H) (fun u : Σ j, I j => planes u.1 u.2) := by
    simp only [Q,cubicGroup,iSup_sigma]
  have hnom : finrank K (cubicGroup (H := H) (fun u : Σ j, I j => planes u.1 u.2)) =
      ∑ j, finrank K (Q j) := by rw [← hsum,finrank_iSup_of_indep _ hi]
  have hp := cubic_separated_prefix (fun u : Σ j, I j => planes u.1 u.2) hn ordinary hnom.ge
  have hn' : 6 ≤ finrank K (B × H) := by rw [Module.finrank_prod]; omega
  have hr : CubicMixedRank (cubicGroup (H := H) (fun u : Σ j, I j => planes u.1 u.2))
      a c b ((∑ j, finrank K (Q j)) + ordinaryCubicNominal (finrank K (B × H)) a c b) := by
    by_cases hb : b = 0
    · simpa only [hb] using hp
    · have hproper : cubicGroup (H := H) (fun u : Σ j, I j => planes u.1 u.2) ≠ ⊤ := by
        intro h
        have heq := hnom
        rw [h,finrank_top,exteriorPower.finrank_eq] at heq
        have hc := cut.resolve_left hb
        change _ + ordinaryCubicNominal _ _ _ _ + _ + _ < _ at hc
        change (∑ j, finrank K (Q j)) + ordinaryCubicNominal _ _ _ _ + _ + _ < _ at hc
        omega
      have hh := cubic_fixed_background_extension
        (cubicGroup (H := H) (fun u : Σ j, I j => planes u.1 u.2))
        (stable_group_cubic _) hproper
        hn' (by omega : 4 ≤ finrank K H) hp (b := b) cut
      simpa only [ordinaryCubicNominal,Nat.mul_zero,Nat.add_zero,add_assoc] using hh
  refine ⟨fun _ => LinearEquiv.refl K _,?_⟩
  have hOrb : orbitSum Q (fun _ => LinearEquiv.refl K _) = ⨆ j, Q j := by
    simp [orbitSum]
  change CubicMixedRank (orbitSum Q (fun _ => LinearEquiv.refl K _)) a c b _
  rwa [hOrb,hsum]

omit [Infinite K] [FiniteDimensional K H] in
/-- Embed a supported tangent group into a larger fixed support while
preserving its whole ambient orbit. -/
theorem map_cubicGroup_of_inclusions {B X Y : Type u}
    [AddCommGroup B] [Module K B] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {I : Type*}
    (planes : I → Submodule K X) (f : X →ₗ[K] B)
    (e : (X × Y) ≃ₗ[K] (B × H))
    (he : e.toLinearMap.comp (LinearMap.inl K X Y) = (LinearMap.inl K B H).comp f) :
    (cubicGroup (H := Y) planes).map (exteriorPower.map 3 e.toLinearMap) =
      cubicGroup (H := H) (fun i => (planes i).map f) := by
  simp only [cubicGroup,Submodule.map_iSup,RankCertificate.map_wedgePiece_equiv,
    ← Submodule.map_comp,he]

end
end BDD.GeneralDegree.CubicAlternative
