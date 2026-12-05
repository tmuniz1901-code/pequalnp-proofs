import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152172_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_152172_aux

open PEqualNP.Outside.L_meta_152172_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845471433603153920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
