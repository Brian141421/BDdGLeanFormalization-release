module

public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.VirtualRetainedCommon
public import BDdGLeanFormalization.GeneralDegree.CubicAlternative.ReverseSeed
import Mathlib.Tactic

open Module exteriorPower ExteriorSquare

namespace BDD.GeneralDegree.CubicAlternative

open Multiway SmallBlocks PacketData UnitTransfer

@[expose] public section

universe u

noncomputable def seed53Background (K : Type u) [Field K] :
    Submodule K (⋀[K]^3 (Fin 48 → K)) :=
  seedExtraSpace K 53

noncomputable def seed53Placed (K : Type u) [Field K] {n : ℕ} (room : 48 ≤ n) :
    Submodule K (⋀[K]^3 (Fin n → K)) :=
  (seed53Background K).map (exteriorPower.map 3 (coordinatePairMap (s := 24) room))

def seed53Spec (n a c b : ℕ) : CubicSpecLiteral :=
  ⟨n,a,c,b,[⟨.localCube,40,1,10,[4,24,6,2]⟩]⟩

private theorem seed53_spec_nominal (n a c b : ℕ) :
    (seed53Spec n a c b).nominal = 40+ordinaryCubicNominal n a c b := by
  simp [seed53Spec,CubicSpecLiteral.nominal,ordinaryCubicNominal]
  ac_rfl

def seed53VirtualCheck (p q : PlanLiteral) (n a c b : ℕ) : Bool :=
  let m := n-1
  let L := (seed53Spec m (a-1) (1+c) (b-p.x)).nominal+p.x
  let D := 3*(a-1+p.x)+c
  let R := Nat.fast_choose m 2-Nat.fast_choose (m-2) 2+D
  decide (p.spec = seed53Spec n a c b ∧ p.rule = .virtual ∧ p.seed = none ∧
    p.removed = 1 ∧ p.allocation = [] ∧ p.quotient = m-2 ∧ 0 < a ∧ p.x ≤ b ∧ 48 ≤ m ∧
    q.spec = seed53Spec m (a-1) (1+c) (b-p.x) ∧
    p.leftRank = L ∧ p.rightRank = R ∧
    L ≤ Nat.fast_choose m 3 ∧ D ≤ Nat.fast_choose (m-2) 2 ∧ L+R = p.spec.nominal)

def seed53ChainCheck (plans : Array PlanLiteral) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, j, n, a, c, b => (plans[j]?).any fun p =>
    (decide (p.spec = seed53Spec n a c b ∧ p.rule = .seed ∧ p.child = none ∧
      p.seed = some 53 ∧ n = 48 ∧ a = 123 ∧ c = 7 ∧ b = 0)) ||
    p.child.any fun i => i < j && (plans[i]?).any fun q =>
      seed53VirtualCheck p q n a c b &&
        seed53ChainCheck plans fuel i (n-1) (a-1) (1+c) (b-p.x)

set_option maxHeartbeats 850000 in
private theorem seed53_virtual_step {K : Type u} [Field K] [CharZero K]
    {m a c b x l : ℕ} (room : 48 ≤ m)
    (left : CubicMixedRank (seed53Placed K room) a (1+c) b l)
    (cap : l+x ≤ m.choose 3) (right : 3*(a+x)+c ≤ (m-2).choose 2) :
    CubicMixedRank (seed53Placed K (by omega : 48 ≤ m+1)) (a+1) c (b+x)
      (l+x+(m.choose 2-(m-2).choose 2+(3*(a+x)+c))) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let f := coordinatePairMap (K := K) (s := 24) room
  let g := coordinatePairMap (K := K) (s := 24) (show 48 ≤ m+1 by omega)
  let d := appendCoordinate K m
  have rank := virtual_supported_common_of_child (by omega) (seed53Background K) f
    cap (by omega) right left
  obtain ⟨e,he⟩ := extend_embeddings d (retainInl f) g
    (LinearMap.inl_injective.comp (coordinatePairMap_injective room))
    (coordinatePairMap_injective (by omega : 48 ≤ m+1))
  have result := rank.map_equiv e
  rw [← Submodule.map_comp,← exteriorPower.map_comp,he] at result
  exact result

set_option maxHeartbeats 850000 in
/-- The archived local seed propagates along the actual virtual common-line
scalar moves, with all retained rank in the original coordinate space. -/
theorem seed53_chain_sound {K : Type u} [Field K] [CharZero K]
    (seed : SeedRankOK (53 : Fin 54)) (plans : Array PlanLiteral)
    {fuel j n a c b : ℕ} (room : 48 ≤ n)
    (check : seed53ChainCheck plans fuel j n a c b = true) :
    CubicMixedRank (seed53Placed K room) a c b (seed53Spec n a c b).nominal := by
  induction fuel generalizing j n a c b with
  | zero => contradiction
  | succ fuel ih =>
    cases hp : plans[j]? with
    | none => simp [seed53ChainCheck,hp] at check
    | some p =>
      simp only [seed53ChainCheck,hp,Option.any,Bool.or_eq_true_iff,decide_eq_true_eq] at check
      rcases check with base | next
      · obtain ⟨_,_,_,_,rfl,rfl,rfl,rfl⟩ := base
        have seedWitness : CubicMixedRank (seed53Background K) 123 7 0 17090 :=
          seed_cubic_of_rank 53 (by decide +kernel) seed
        let H := Fin 48 → K
        let f := coordinatePairMap (K := K) (s := 24) (n := 48) (by decide)
        obtain ⟨e,he⟩ := extend_embeddings (LinearEquiv.refl K H) LinearMap.id f
          (fun _ _ h => h) (coordinatePairMap_injective (by decide))
        rw [LinearMap.comp_id] at he
        have result := seedWitness.map_equiv e
        rw [he] at result
        exact result
      · cases hc : p.child with
        | none => simp [hc] at next
        | some i =>
          cases hq : plans[i]? with
          | none => simp [hc,hq] at next
          | some q =>
            simp only [hc,hq,Bool.and_eq_true] at next
            obtain ⟨_,peel,smaller⟩ := next
            simp only [seed53VirtualCheck,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at peel
            obtain ⟨eq,_,_,_,_,_,ha,hx,small,_,_,_,cap,sqr,total⟩ := peel
            have ranked := seed53_virtual_step small (ih small smaller) cap sqr
            rw [Nat.sub_add_cancel hx,Nat.sub_add_cancel (by omega : 1 ≤ a),total,eq] at ranked
            have eq' : n-1+1 = n := by omega
            have resize (v : ℕ) (ev : v = n) (fit : 48 ≤ v)
                (rank : CubicMixedRank (seed53Placed K fit) a c b (seed53Spec n a c b).nominal) :
                CubicMixedRank (seed53Placed K (fit.trans_eq ev)) a c b (seed53Spec n a c b).nominal := by
              subst v
              exact rank
            exact resize (n-1+1) eq' (by omega) ranked

/-- The seven archived virtual common-line moves for the left right
subsystem of `(4,53,1855)`. -/
def seed53HistoricalPlans : Array PlanLiteral :=
  #[
    {sourceId := 0, spec := seed53Spec 48 123 7 0, rule := .seed, seed := some 53},
    {sourceId := 1, spec := seed53Spec 49 124 6 0, rule := .virtual,
      child := some 0, removed := 1, quotient := 46, x := 0,
      leftRank := 17090, rightRank := 468},
    {sourceId := 2, spec := seed53Spec 50 125 5 0, rule := .virtual,
      child := some 1, removed := 1, quotient := 47, x := 0,
      leftRank := 17558, rightRank := 472},
    {sourceId := 3, spec := seed53Spec 51 126 4 202, rule := .virtual,
      child := some 2, removed := 1, quotient := 48, x := 202,
      leftRank := 18232, rightRank := 1082},
    {sourceId := 4, spec := seed53Spec 52 127 3 467, rule := .virtual,
      child := some 3, removed := 1, quotient := 49, x := 265,
      leftRank := 19579, rightRank := 1275},
    {sourceId := 5, spec := seed53Spec 53 128 2 747, rule := .virtual,
      child := some 4, removed := 1, quotient := 50, x := 280,
      leftRank := 21134, rightRank := 1324},
    {sourceId := 6, spec := seed53Spec 54 129 1 1043, rule := .virtual,
      child := some 5, removed := 1, quotient := 51, x := 296,
      leftRank := 22754, rightRank := 1376},
    {sourceId := 7, spec := seed53Spec 55 130 0 1356, rule := .virtual,
      child := some 6, removed := 1, quotient := 52, x := 313,
      leftRank := 24443, rightRank := 1431}]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem seed53_historical_chain_checked :
    seed53ChainCheck seed53HistoricalPlans 8 7 55 130 0 1356 = true := by
  decide +kernel

/-- The rank in the actual seed-53 coordinate space in ambient dimension
55, after the seven archived transfers. -/
theorem seed53_historical_chain_rank {K : Type u} [Field K] [CharZero K]
    (seed : SeedRankOK (53 : Fin 54)) :
    CubicMixedRank (seed53Placed K (n := 55) (by decide)) 130 0 1356 25874 :=
  seed53_chain_sound seed seed53HistoricalPlans (by decide) seed53_historical_chain_checked


end
end BDD.GeneralDegree.CubicAlternative
