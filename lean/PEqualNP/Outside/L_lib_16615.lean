import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_16615 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17673520511545831406 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  decide +kernel
