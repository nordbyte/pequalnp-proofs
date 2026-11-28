import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_59355 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 19 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551358 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩,
       ⟨.or, [0, 5]⟩,
       ⟨.or, [2, 7]⟩,
       ⟨.or, [0, 1]⟩,
       ⟨.or, [1, 6]⟩,
       ⟨.or, [2, 10]⟩,
       ⟨.and, [6, 8]⟩,
       ⟨.not, [9]⟩,
       ⟨.or, [4, 13]⟩,
       ⟨.and, [4, 11]⟩,
       ⟨.and, [9, 11]⟩,
       ⟨.and, [8, 16]⟩,
       ⟨.not, [12]⟩,
       ⟨.and, [18, 14]⟩,
       ⟨.or, [17, 19]⟩,
       ⟨.not, [15]⟩,
       ⟨.and, [21, 20]⟩], 22⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
