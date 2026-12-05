import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149139_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_149139_aux

open PEqualNP.Outside.L_meta_149139_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1012234645561683468 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
