import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_17139 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196896790200172672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  decide +kernel
