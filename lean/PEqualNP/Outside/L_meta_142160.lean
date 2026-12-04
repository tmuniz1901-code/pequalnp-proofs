import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142160_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_142160_aux

open PEqualNP.Outside.L_meta_142160_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785074605195264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
