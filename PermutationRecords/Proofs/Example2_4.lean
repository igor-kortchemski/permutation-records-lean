module

public import PermutationRecords.Defs

/-!
# Proof of Example 2.4

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

namespace PermutationRecords.Proofs.Example2_4

/-- Example 2.4, by evaluation. -/
theorem main : (fun i => inversionCode examplePerm i) = ![0, 0, 1, 3, 1, 0, 5, 5] := by
  decide

end PermutationRecords.Proofs.Example2_4
