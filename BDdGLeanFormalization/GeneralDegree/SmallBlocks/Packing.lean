module

public import BDdGLeanFormalization.GeneralDegree.Replay
import Mathlib.Tactic

/-! # Exact FIVE/TWO labels and grouped-square checker extraction -/

namespace BDD.GeneralDegree.SmallBlocks

@[expose] public section

def blocks (u v : ℕ) : List BlockMultiplicity :=
  (if u = 0 then [] else [⟨.five,u⟩]) ++ (if v = 0 then [] else [⟨.two,v⟩])

theorem blocks_valid (u v : ℕ) : blocksValid (blocks u v) = true := by
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp [blocks,blocksValid,LocalBlock.valid,hu,hv,Nat.pos_iff_ne_zero]

theorem blocks_injective {u v u' v' : ℕ} (h : blocks u v = blocks u' v') :
    u = u' ∧ v = v' := by
  have five := congrArg (fun l : List BlockMultiplicity =>
    (l.map fun b => if b.block = .five then b.count else 0).sum) h
  have two := congrArg (fun l : List BlockMultiplicity =>
    (l.map fun b => if b.block = .two then b.count else 0).sum) h
  have evalFive (a b : ℕ) :
      ((blocks a b).map fun x => if x.block = .five then x.count else 0).sum = a := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [blocks,ha,hb]
  have evalTwo (a b : ℕ) :
      ((blocks a b).map fun x => if x.block = .two then x.count else 0).sum = b := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [blocks,ha,hb]
  exact ⟨by simpa only [evalFive] using five, by simpa only [evalTwo] using two⟩

theorem blocks_plane_count (u v : ℕ) :
    ((blocks u v).map fun x => x.block.shape.planes*x.count).sum = 3*u+4*v := by
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [blocks,hu,hv,LocalBlock.shape]

/-- Literal allocation entries appear precisely for the labels present in the checker. -/
def allocationFor (u v u₁ v₁ : ℕ) : List ℕ :=
  (if u = 0 then [] else [u₁]) ++ (if v = 0 then [] else [v₁])

structure Packed (n u v : ℕ) (allocation : List ℕ) where
  fiveFirst : ℕ
  twoFirst : ℕ
  five_le : fiveFirst ≤ u
  two_le : twoFirst ≤ v
  allocation_eq : allocation = allocationFor u v fiveFirst twoFirst
  dimension : 11 ≤ n
  first : 3*fiveFirst+4*twoFirst+8 ≤ n
  second : 3*(u-fiveFirst)+4*(v-twoFirst)+5 ≤ n

theorem packing_iff {n u v : ℕ} {l : List ℕ} :
    checkSquarePacking n (blocks u v) l = true ↔ Nonempty (Packed n u v l) := by
  constructor
  · intro hp
    by_cases hu : u = 0 <;> by_cases hv : v = 0
    · have hlen : l.length = 0 := by
        simp [checkSquarePacking, blocks, hu, hv] at hp
        simpa using hp.2.1
      have he := List.length_eq_zero_iff.mp hlen
      subst l
      simp [checkSquarePacking,blocks,hu,hv] at hp
      exact ⟨⟨0,0,by omega,by omega,by simp [allocationFor,hu,hv],by omega,by omega,by omega⟩⟩
    · have hlen : l.length = 1 := by
        simp [checkSquarePacking, blocks, hu, hv] at hp
        exact hp.1.2.1
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hlen
      simp [checkSquarePacking,blocks,hu,hv,LocalBlock.squareSlots,LocalBlock.shape] at hp
      exact ⟨⟨0,y,by omega,by tauto,by simp [allocationFor,hu,hv],by tauto,by omega,by omega⟩⟩
    · have hlen : l.length = 1 := by
        simp [checkSquarePacking, blocks, hu, hv] at hp
        exact hp.1.2.1
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hlen
      simp [checkSquarePacking,blocks,hu,hv,LocalBlock.squareSlots,LocalBlock.shape] at hp
      exact ⟨⟨x,0,by tauto,by omega,by simp [allocationFor,hu,hv],by tauto,by omega,by omega⟩⟩
    · have hlen : l.length = 2 := by
        simp [checkSquarePacking, blocks, hu, hv] at hp
        exact hp.1.2.1
      rcases l with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩ <;> simp at hlen
      simp [checkSquarePacking,blocks,hu,hv,LocalBlock.squareSlots,LocalBlock.shape] at hp
      exact ⟨⟨x,y,by tauto,by tauto,by simp [allocationFor,hu,hv],by tauto,by omega,by omega⟩⟩
  · rintro ⟨⟨x,y,hx,hy,rfl,hn,h₁,h₂⟩⟩
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
      simp [checkSquarePacking,blocks,allocationFor,hu,hv,LocalBlock.squareSlots,LocalBlock.shape,
        Nat.mul_comm _ 3,Nat.mul_comm _ 4] <;> omega

theorem groupedSquare_facts {s : MixedState} {l : List ℕ} {u v : ℕ}
    (hb : s.blocks = blocks u v) (hc : Terminal.check s (.groupedSquare l) = true) :
    ∃ ps, s.projections = some ps ∧ s.validBudget ps = true ∧ s.offset = 0 ∧
      s.dual = true ∧ s.height = 2 ∧ s.tag = .cone ∧ s.tangents ≤ 1 ∧
      3*(s.cones+3*u+4*v) = (s.degree+2-2*s.tangents).choose 2 ∧
      Nonempty (Packed (s.degree+2-2*s.tangents) u v l) := by
  cases hp : s.projections with
  | none => simp [Terminal.check,hp,pure,Id.run] at hc
  | some ps =>
    simp only [Terminal.check,hp,pure,Id.run] at hc
    split at hc
    · simp at hc
    · rename_i hv
      have hvalid : (s.validBudget ps && decide (s.offset = 0)) = true := by
        cases he : (s.validBudget ps && decide (s.offset = 0)) <;> simp_all
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hvalid
      simp only [Bool.and_eq_true,decide_eq_true_eq,← Nat.choose_eq_fast_choose] at hc
      obtain ⟨⟨⟨hd,hh,ht,ha,hr⟩,_⟩,hpack⟩ := hc
      rw [hb,blocks_plane_count] at hr
      exact ⟨ps,rfl,hvalid.1,hvalid.2,hd,hh,ht,ha,by simpa only [Nat.add_assoc] using hr,
        packing_iff.mp (hb ▸ hpack)⟩

end
end BDD.GeneralDegree.SmallBlocks
