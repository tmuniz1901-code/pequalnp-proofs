import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_16785 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080313031083035306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  decide +kernel
