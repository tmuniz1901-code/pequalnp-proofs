import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141728_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 2]⟩], 9⟩

end PEqualNP.Outside.L_meta_141728_aux

open PEqualNP.Outside.L_meta_141728_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141728 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211106232582144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
