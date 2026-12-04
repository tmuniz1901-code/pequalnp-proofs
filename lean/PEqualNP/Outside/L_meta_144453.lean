import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144453_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_144453_aux

open PEqualNP.Outside.L_meta_144453_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611474908973580287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
