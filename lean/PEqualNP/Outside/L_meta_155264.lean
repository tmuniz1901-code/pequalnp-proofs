import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155264_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155264_aux

open PEqualNP.Outside.L_meta_155264_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155264 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844489354641408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
