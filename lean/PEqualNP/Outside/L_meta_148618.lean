import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148618_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [2]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_148618_aux

open PEqualNP.Outside.L_meta_148618_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289301308298227663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
