import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152328_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152328_aux

open PEqualNP.Outside.L_meta_152328_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152328 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098608082876828219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
