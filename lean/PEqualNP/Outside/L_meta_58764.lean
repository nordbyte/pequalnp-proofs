import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_58764 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893614 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩,
       ⟨.or, [0, 2]⟩,
       ⟨.or, [1, 5]⟩,
       ⟨.or, [3, 8]⟩,
       ⟨.and, [7, 9]⟩,
       ⟨.or, [7, 8]⟩,
       ⟨.not, [11]⟩,
       ⟨.or, [10, 12]⟩,
       ⟨.or, [3, 5]⟩,
       ⟨.and, [1, 14]⟩,
       ⟨.or, [13, 15]⟩,
       ⟨.or, [6, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
