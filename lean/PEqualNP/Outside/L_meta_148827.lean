import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148827_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_148827_aux

open PEqualNP.Outside.L_meta_148827_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148827 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149093507904960503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
