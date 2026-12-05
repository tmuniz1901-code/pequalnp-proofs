import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149058_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_149058_aux

open PEqualNP.Outside.L_meta_149058_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687778646837448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
