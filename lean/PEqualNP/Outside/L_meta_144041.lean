import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144041_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_144041_aux

open PEqualNP.Outside.L_meta_144041_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098878305039286271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
