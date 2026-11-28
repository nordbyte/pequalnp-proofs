import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58973 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442298 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩,
       ⟨.or, [1, 0]⟩,
       ⟨.or, [3, 0]⟩,
       ⟨.or, [5, 4]⟩,
       ⟨.or, [5, 6]⟩,
       ⟨.or, [4, 8]⟩,
       ⟨.not, [11]⟩,
       ⟨.not, [10]⟩,
       ⟨.and, [2, 12]⟩,
       ⟨.and, [3, 13]⟩,
       ⟨.and, [7, 9]⟩,
       ⟨.and, [0, 1]⟩,
       ⟨.or, [14, 15]⟩,
       ⟨.or, [18, 16]⟩,
       ⟨.or, [19, 17]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
