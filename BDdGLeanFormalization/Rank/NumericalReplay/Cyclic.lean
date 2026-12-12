import BDdGLeanFormalization.Rank.NumericalReplay.CyclicAssembly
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
  let assembled := joinChunks (pointCof.size*d) (cyclicChunk e p k (n-k) seedCof pointCof) n
  let orbitRank := assembled.rank
  let residual := assembled.columns
  let size := assembled.width
  unless size + orbitRank == e.characters.size do
    throw (IO.userError "cyclic rank and quotient width")
  unless residual.all (·.size == size) do
    throw (IO.userError "cyclic quotient dimensions")
  let mut state := PrimeState.empty size p
  let mut ranks := #[]
  let mut used := 0
  for r in orders do
    let limit := (r-orbitPoints)*d
    unless used ≤ limit do throw (IO.userError "cyclic prefixes must be ordered")
    state := insertSlice residual used (limit-used) state
    used := limit
    ranks := ranks.push (orbitRank+state.rank)
  return (e.characters.size, ranks)

end BDD.NumericalReplay
