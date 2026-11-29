import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65682

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
     ⟨.or, [2, 3]⟩,
     ⟨.or, [10, 5]⟩,
     ⟨.or, [4, 7]⟩,
     ⟨.or, [8, 12]⟩,
     ⟨.or, [9, 12]⟩,
     ⟨.or, [13, 14]⟩,
     ⟨.and, [13, 15]⟩,
     ⟨.or, [11, 17]⟩,
     ⟨.or, [6, 18]⟩,
     ⟨.and, [16, 19]⟩], 20⟩

lemma witnessMonotone : Monotone2 witness := by
  simp [Monotone2, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 11 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 20362438 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_65682

theorem PEqualNP.Outside.L_meta_65682 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20362438 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_65682 in
  exact ⟨witness, witnessMonotone, witnessReadsBack, by decide, witnessCorrect⟩
