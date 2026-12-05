import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150325_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_150325_aux

open PEqualNP.Outside.L_meta_150325_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150325 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480567680595060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
