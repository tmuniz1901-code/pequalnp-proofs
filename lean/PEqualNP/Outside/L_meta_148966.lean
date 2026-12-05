import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148966_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_148966_aux

open PEqualNP.Outside.L_meta_148966_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043208172776122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
