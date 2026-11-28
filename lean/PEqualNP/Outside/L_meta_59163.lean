import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_59163 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270551214 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩,
       ⟨.or, [2, 3]⟩,
       ⟨.not, [4]⟩,
       ⟨.and, [1, 8]⟩,
       ⟨.not, [7]⟩,
       ⟨.or, [3, 10]⟩,
       ⟨.and, [2, 11]⟩,
       ⟨.or, [8, 10]⟩,
       ⟨.or, [5, 9]⟩,
       ⟨.and, [6, 10]⟩,
       ⟨.and, [14, 15]⟩,
       ⟨.or, [12, 15]⟩,
       ⟨.or, [14, 17]⟩,
       ⟨.not, [18]⟩,
       ⟨.or, [16, 19]⟩,
       ⟨.and, [13, 20]⟩], 21⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
