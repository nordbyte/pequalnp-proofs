import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64480

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
     ⟨.or, [3, 5]⟩,
     ⟨.or, [4, 6]⟩,
     ⟨.or, [0, 7]⟩,
     ⟨.or, [9, 11]⟩,
     ⟨.or, [10, 11]⟩,
     ⟨.or, [8, 12]⟩,
     ⟨.or, [6, 15]⟩,
     ⟨.and, [14, 16]⟩,
     ⟨.and, [13, 17]⟩,
     ⟨.or, [18, 19]⟩], 20⟩

lemma witnessMonotone : Monotone2 witness := by
  simp [Monotone2, witness, Set.mem_insert_iff]

lemma witnessReadsBack : NestedCover.ReadsBack 10 witness := by
  intro i hi w hw
  have bound : i < 11 := by simpa [witness] using hi
  interval_cases i <;> simp [NestedCover.gateAt, witness] at hw <;> omega

lemma witnessCorrect :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) =>
      Nat.testBit 18288771 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_64480

theorem PEqualNP.Outside.L_meta_64480 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18288771 (5 * i.val + j.val)) C) := by
  open PEqualNP.Outside.L_meta_64480 in
  exact ⟨witness, witnessMonotone, witnessReadsBack, by decide, witnessCorrect⟩
