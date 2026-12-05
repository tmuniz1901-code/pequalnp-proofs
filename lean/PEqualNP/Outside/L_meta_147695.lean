import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147695_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_147695_aux

open PEqualNP.Outside.L_meta_147695_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147695 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444773718723459832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
