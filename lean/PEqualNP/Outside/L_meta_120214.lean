import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120214

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [1, 7]⟩,
    ⟨.or, [4, 8]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [3, 6]⟩,
    ⟨.not, [11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩,
    ⟨.or, [12, 18]⟩, ⟨.or, [5, 19]⟩], 20⟩

private theorem witness_fanin : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_120214

theorem PEqualNP.Outside.L_meta_120214 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423843 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_120214.witness, PEqualNP.Outside.L_meta_120214.witness_fanin,
    by decide, by decide, by decide +kernel⟩
