import BDdGLeanFormalization.Rank.NumericalReplay.CyclicTangent
import BDdGLeanFormalization.Rank.NestedPilot.Compute

namespace BDD.NumericalReplay

open NestedPilot

def cyclic (input : CyclicInput) (orders : Array Nat) : IO (Nat × Array Nat) := do
  let {n,k,p,groupOrder := _,zeta,weights,seeds,points,orbits} := input
  unless input.headerOK do
    throw (IO.userError "invalid cyclic header or graph chart")
  let powers := cyclicPowers n p zeta
  for i in [:seeds.size] do
    unless sameOrbit seeds[i]! orbits[i]! weights powers p do
      throw (IO.userError s!"cyclic orbit {i} does not match the stored points")
  let orbitPoints := n*seeds.size
  let maximum := orders.foldl max 0
  unless !orders.isEmpty && orders.all (fun r => orbitPoints ≤ r && r ≤ orbitPoints+points.size) do
    throw (IO.userError "invalid cyclic prefix")
  let e := Exterior.make ⟨k,n,n,weights,#[]⟩ true
  unless checkParents e k do throw (IO.userError "invalid exterior recurrence")
  unless checkCyclicRows e n k (choose n k) weights do throw (IO.userError "invalid cyclic rows")
  let seedCof := seeds.map (cofactors e p)
  let pointCof := (points.extract 0 (maximum-orbitPoints)).map (cofactors e p)
  let d := k*(n-k)+1
  let mut orbitRank := 0
  let mut residual : Array Dense := Array.replicate ((maximum-orbitPoints)*d) #[]
  for i in [:n] do
    let rows := characterRows e k i
    let table := axisTable e rows k (n-k)
    let block := seedBlock table rows p k (n-k) seedCof
    orbitRank := orbitRank+block.rank
    let kept := block.keep
    if !kept.isEmpty then
      for j in [:pointCof.size] do
        let cols := tangent table rows p k (n-k) pointCof[j]!
        for a in [:cols.size] do
          let column := block.project kept cols[a]!
          residual := residual.modify (j*d+a) (· ++ column)
    IO.println s!"character {i+1}/{n}, rank {block.rank}, residual {kept.size}"
  let size := e.characters.size-orbitRank
  unless residual.all (·.size == size) do
    throw (IO.userError "cyclic quotient dimensions")
  let mut state := PrimeState.empty size p
  let mut ranks := #[]
  let mut used := 0
  for r in orders do
    let limit := (r-orbitPoints)*d
    unless used ≤ limit do throw (IO.userError "cyclic prefixes must be ordered")
    for j in [used:limit] do state := state.insert residual[j]!
    used := limit
    ranks := ranks.push (orbitRank+state.rank)
  return (e.characters.size, ranks)

end BDD.NumericalReplay
