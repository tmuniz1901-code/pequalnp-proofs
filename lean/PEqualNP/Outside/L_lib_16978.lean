import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_16978 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71209857648748712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  decide +kernel
