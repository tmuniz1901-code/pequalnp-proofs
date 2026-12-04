import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140126_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140126_aux

open PEqualNP.Outside.L_meta_140126_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6160736820649743743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
