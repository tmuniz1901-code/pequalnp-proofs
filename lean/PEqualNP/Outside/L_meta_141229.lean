import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141229_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 2]⟩], 9⟩

end PEqualNP.Outside.L_meta_141229_aux

open PEqualNP.Outside.L_meta_141229_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141229 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294068863733915648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
