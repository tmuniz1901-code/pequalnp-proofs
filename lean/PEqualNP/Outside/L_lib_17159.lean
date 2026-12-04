import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17159 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659332696947620876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  decide +kernel
