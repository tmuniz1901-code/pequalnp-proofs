import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158448_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_158448_aux

open PEqualNP.Outside.L_meta_158448_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994889838034943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
