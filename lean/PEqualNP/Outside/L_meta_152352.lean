import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152352_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152352_aux

open PEqualNP.Outside.L_meta_152352_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (36170084271554688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
