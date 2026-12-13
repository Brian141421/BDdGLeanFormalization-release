import BDdGLeanFormalization.Rank.NumericalReplay.CyclicAssembly

open BDD.NumericalReplay

-- A wide modular update has intermediate values outside UInt32.
example : ((PrimeState.empty 2 2147483647).insert #[1, 2147483646]
    |>.insert #[2147483646, 1]).rank = 1 := by decide +kernel

example : ((PrimeState.empty 2 2147483647).insert #[1, 2147483646]
    |>.insert #[2147483646, 2]).rank = 2 := by decide +kernel

-- The prime fits in a UInt32, but exceeds one byte. Exact quotient coordinates
-- must agree with subtracting the first coordinate times the normalized pivot.
example :
    let s := (PrimeState.empty 3 311).insert #[1, 309, 310]
    s.project s.keep #[310, 5, 6] = #[3, 5] := by decide +kernel

-- This check executes the binary code. It crosses a 64-bit limb, clears the
-- upper pivot, and detects the dependence in the lower limb.
#eval show IO Unit from do
  let s := (BinaryState.empty (Array.range 66)).push 3 #[64, 0]
  let t := s.push 3 #[64, 1]
  unless t.rank == 2 && (t.push 3 #[0, 1]).rank == 2 do
    throw (IO.userError "binary limb-boundary regression")

-- Cross a point boundary and concatenate with a fully eliminated block.
-- The latter has no cached points and must never index its empty table.
example :
    let a : QuotientChunk := ⟨0, 1, 2, #[#[#[1], #[2]], #[#[3], #[4]]]⟩
    let b : QuotientChunk := ⟨1, 0, 2, #[]⟩
    let t := joinChunks 4 (fun i => if i == 0 then a else b) 2
    t.rank = 1 ∧ t.width = 1 ∧ t.columns = #[#[1], #[2], #[3], #[4]] := by
  decide +kernel
