import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_13352 :
  let edges : List (Nat × Nat) := [(0,1),(0,6),(0,7),(0,8),(1,2),(1,5),(1,7),(1,8),(2,3),(2,5),(2,8),(3,4),(3,6),(4,5),(4,7),(5,6),(5,8),(6,8),(7,8)]; let x : List Int := [0,0,3,3,2,0,-3,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (18 : Int) ∧ d - a = (103 : Int) ∧ bh 2 = (184 : Int) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
