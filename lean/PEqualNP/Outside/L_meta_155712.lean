import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155712_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155712_aux

open PEqualNP.Outside.L_meta_155712_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155712 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573994710695935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
