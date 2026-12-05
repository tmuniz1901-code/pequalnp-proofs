import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149117_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_149117_aux

open PEqualNP.Outside.L_meta_149117_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736002284550933504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
