module

public import PermutationRecords.Defs

/-!
# Proof of Example 2.2

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

namespace PermutationRecords.Proofs.Example2_2

/-- Example 2.2, by evaluation. -/
theorem main :
    (recordPositions examplePerm).image (fun j => (examplePerm j).val + 1) = {4, 7, 8} ∧
      rec examplePerm = 3 ∧ srec examplePerm = 9 := by
  decide

end PermutationRecords.Proofs.Example2_2
