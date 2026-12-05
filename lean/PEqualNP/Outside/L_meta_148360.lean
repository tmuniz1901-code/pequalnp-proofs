import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148360_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_148360_aux

open PEqualNP.Outside.L_meta_148360_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388629994995711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
