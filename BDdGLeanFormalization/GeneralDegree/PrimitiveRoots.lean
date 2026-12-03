module

public import BDdGLeanFormalization.GeneralDegree.Arithmetic

/-! # Direct rank requests identified in the supplied census tables -/

namespace BDD.GeneralDegree

@[expose] public section

/-- An exact list of requests, with the indicated source for the missing witness data.
The Gr(4,8) filling order is omitted here because it has an independent Lean proof. -/
def cyclicRootRequests : List RootKey := [
  ⟨4,5,6⟩, ⟨4,6,8⟩, ⟨4,6,9⟩, ⟨4,7,11⟩,
  ⟨4,7,12⟩, ⟨4,8,15⟩, ⟨4,9,19⟩, ⟨4,9,20⟩,
  ⟨4,10,24⟩, ⟨4,10,25⟩, ⟨4,11,30⟩, ⟨4,11,31⟩,
  ⟨4,12,37⟩, ⟨4,12,38⟩, ⟨4,13,44⟩, ⟨4,13,45⟩,
  ⟨4,14,53⟩, ⟨4,14,54⟩, ⟨4,15,63⟩, ⟨4,15,64⟩,
  ⟨4,16,74⟩, ⟨4,16,75⟩, ⟨4,17,86⟩, ⟨4,17,87⟩,
  ⟨4,18,100⟩, ⟨4,18,101⟩, ⟨4,19,115⟩, ⟨4,20,131⟩,
  ⟨4,20,132⟩, ⟨4,21,148⟩, ⟨4,21,149⟩, ⟨4,22,167⟩,
  ⟨4,22,168⟩, ⟨4,23,188⟩, ⟨4,23,189⟩, ⟨4,24,211⟩,
  ⟨4,24,212⟩, ⟨4,25,235⟩, ⟨4,25,236⟩, ⟨4,26,261⟩,
  ⟨4,27,288⟩, ⟨4,27,289⟩, ⟨4,28,318⟩, ⟨4,28,319⟩,
  ⟨4,29,349⟩, ⟨4,29,350⟩, ⟨4,30,383⟩, ⟨4,30,384⟩,
  ⟨4,31,418⟩, ⟨4,31,419⟩, ⟨4,32,456⟩, ⟨4,32,457⟩,
  ⟨4,33,496⟩, ⟨4,33,497⟩, ⟨4,34,538⟩, ⟨4,34,539⟩,
  ⟨4,35,583⟩, ⟨4,35,584⟩, ⟨4,37,679⟩, ⟨4,37,680⟩]

def smallDirectRootRequests : List RootKey := [
  ⟨5,5,9⟩, ⟨5,5,10⟩, ⟨5,6,14⟩, ⟨5,6,15⟩,
  ⟨5,7,22⟩, ⟨5,8,31⟩, ⟨5,8,32⟩, ⟨5,9,43⟩,
  ⟨5,9,44⟩, ⟨5,10,58⟩, ⟨5,10,59⟩, ⟨6,6,24⟩,
  ⟨6,6,25⟩, ⟨6,7,39⟩, ⟨6,7,40⟩, ⟨6,8,61⟩,
  ⟨6,8,62⟩, ⟨6,9,91⟩, ⟨7,7,68⟩, ⟨7,7,69⟩,
  ⟨7,8,112⟩, ⟨7,8,113⟩]

def nestedSignRootRequests : List RootKey := [
  ⟨5,11,78⟩, ⟨5,12,101⟩, ⟨5,12,102⟩, ⟨5,13,129⟩,
  ⟨5,13,130⟩, ⟨5,14,163⟩, ⟨5,14,164⟩, ⟨5,15,204⟩,
  ⟨5,16,251⟩, ⟨5,16,252⟩, ⟨5,17,306⟩, ⟨5,17,307⟩,
  ⟨5,18,369⟩, ⟨5,18,370⟩, ⟨5,19,442⟩, ⟨5,19,443⟩,
  ⟨5,20,526⟩, ⟨5,20,527⟩, ⟨5,21,620⟩, ⟨5,21,621⟩,
  ⟨5,22,727⟩, ⟨5,22,728⟩, ⟨5,23,847⟩, ⟨5,23,848⟩,
  ⟨5,24,981⟩, ⟨5,24,982⟩, ⟨5,25,1131⟩, ⟨5,26,1297⟩,
  ⟨5,26,1298⟩, ⟨5,27,1480⟩, ⟨5,27,1481⟩, ⟨5,28,1683⟩,
  ⟨5,28,1684⟩, ⟨5,29,1905⟩, ⟨5,29,1906⟩, ⟨5,30,2149⟩,
  ⟨5,30,2150⟩, ⟨5,31,2416⟩, ⟨5,31,2417⟩, ⟨5,32,2707⟩,
  ⟨5,32,2708⟩, ⟨5,33,3023⟩, ⟨5,33,3024⟩, ⟨5,34,3367⟩,
  ⟨5,35,3738⟩, ⟨5,35,3739⟩, ⟨5,36,4140⟩, ⟨5,36,4141⟩,
  ⟨5,37,4574⟩, ⟨5,38,5040⟩, ⟨5,39,5541⟩, ⟨5,40,6079⟩,
  ⟨6,10,131⟩, ⟨6,10,132⟩, ⟨6,11,184⟩, ⟨6,11,185⟩,
  ⟨6,12,254⟩, ⟨6,12,255⟩, ⟨6,13,343⟩, ⟨6,13,344⟩,
  ⟨6,14,456⟩, ⟨6,15,596⟩, ⟨6,15,597⟩, ⟨6,16,769⟩,
  ⟨6,16,770⟩, ⟨6,17,980⟩, ⟨6,17,981⟩, ⟨6,18,1234⟩,
  ⟨6,18,1235⟩, ⟨6,19,1540⟩, ⟨6,20,1902⟩, ⟨6,20,1903⟩,
  ⟨6,21,2330⟩, ⟨6,21,2331⟩, ⟨6,22,2832⟩, ⟨6,22,2833⟩,
  ⟨6,23,3418⟩, ⟨6,25,4876⟩, ⟨6,26,5772⟩, ⟨6,27,6795⟩,
  ⟨7,9,178⟩, ⟨7,9,179⟩, ⟨7,10,273⟩, ⟨7,10,274⟩,
  ⟨7,11,408⟩, ⟨7,12,592⟩, ⟨7,12,593⟩, ⟨7,13,842⟩,
  ⟨7,13,843⟩, ⟨7,14,1174⟩, ⟨7,14,1175⟩, ⟨7,15,1608⟩,
  ⟨7,15,1609⟩, ⟨7,16,2169⟩, ⟨7,16,2170⟩, ⟨7,18,3785⟩,
  ⟨7,19,4909⟩, ⟨8,8,198⟩, ⟨8,9,333⟩, ⟨8,9,334⟩,
  ⟨8,10,540⟩, ⟨8,10,541⟩, ⟨8,11,849⟩, ⟨8,11,850⟩,
  ⟨8,12,1298⟩, ⟨8,12,1299⟩, ⟨8,13,1938⟩, ⟨8,14,2830⟩,
  ⟨8,15,4052⟩, ⟨9,9,592⟩, ⟨9,9,593⟩, ⟨9,10,1015⟩,
  ⟨9,10,1016⟩, ⟨9,11,1679⟩, ⟨9,11,1680⟩, ⟨10,10,1829⟩,
  ⟨10,10,1830⟩, ⟨10,11,3178⟩]

def quarticReuseRootRequests : List RootKey := [
  ⟨5,37,4573⟩, ⟨5,38,5039⟩, ⟨5,40,6078⟩]

/-- Primitive ordinary roots from the tables. The three reuse keys are derived roots. -/
def directRootRequests : List RootKey :=
  cyclicRootRequests ++ smallDirectRootRequests ++ nestedSignRootRequests

private def ValidKey (z : RootKey) : Prop :=
  let n := Nat.fast_choose (z.degree+z.height) z.degree
  let t := tangentSize z.degree z.height
  4 ≤ z.degree ∧ z.degree ≤ z.height ∧ z.height < finiteCutoff z.degree ∧
    (z.order = n/t ∨ z.order = (n+t-1)/t)

private instance (z : RootKey) : Decidable (ValidKey z) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem validKey_iff (z : RootKey) : ValidKey z ↔ InFiniteBand z := by
  rw [ValidKey, ← Nat.choose_eq_fast_choose]
  rfl

private theorem checkKeys {zs : List RootKey} (h : zs.all (fun z => decide (ValidKey z)) = true)
    {z : RootKey} (hz : z ∈ zs) : InFiniteBand z :=
  (validKey_iff z).mp (of_decide_eq_true (List.all_eq_true.mp h z hz))

set_option maxRecDepth 10000 in
theorem directRootRequests_sound {z : RootKey} (hz : z ∈ directRootRequests) :
    InFiniteBand z := by
  refine checkKeys ?_ hz
  decide +kernel

theorem quarticReuseRootRequests_sound {z : RootKey} (hz : z ∈ quarticReuseRootRequests) :
    InFiniteBand z := by
  refine checkKeys ?_ hz
  decide +kernel

set_option maxRecDepth 10000 in
theorem directRootRequests_nodup : directRootRequests.Nodup := by decide +kernel

theorem rootRequest_counts :
    cyclicRootRequests.length = 60 ∧ smallDirectRootRequests.length = 22 ∧
      nestedSignRootRequests.length = 118 ∧ quarticReuseRootRequests.length = 3 := by decide +kernel

/-- Direct root keys now backed by a characteristic-zero rank theorem. -/
def provedDirectKeys : List RootKey := [⟨5,5,9⟩, ⟨5,5,10⟩, ⟨4,5,6⟩]

def pendingDirectRootRequests : List RootKey :=
  directRootRequests.filter (fun key => decide (key ∉ provedDirectKeys))

theorem mem_pendingDirectRootRequests (key : RootKey) :
    key ∈ pendingDirectRootRequests ↔ key ∈ directRootRequests ∧ key ∉ provedDirectKeys := by
  simp [pendingDirectRootRequests]

theorem pendingDirectRootRequests_length : pendingDirectRootRequests.length = 197 := by
  decide +kernel

end

end BDD.GeneralDegree
