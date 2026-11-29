import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68560 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57969921678 (6 * i.val + j.val)) C) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [7, 9]⟩,
      ⟨.or, [8, 11]⟩,
      ⟨.or, [6, 10]⟩,
      ⟨.or, [12, 8]⟩,
      ⟨.or, [12, 10]⟩,
      ⟨.or, [16, 11]⟩,
      ⟨.or, [13, 9]⟩,
      ⟨.or, [13, 14]⟩,
      ⟨.and, [0, 15]⟩,
      ⟨.and, [1, 17]⟩,
      ⟨.and, [2, 18]⟩,
      ⟨.and, [3, 14]⟩,
      ⟨.and, [5, 19]⟩,
      ⟨.or, [20, 21]⟩,
      ⟨.or, [22, 23]⟩,
      ⟨.or, [4, 24]⟩,
      ⟨.or, [25, 26]⟩,
      ⟨.or, [27, 28]⟩], 29⟩
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj i hi
    change j < 18 at hj
    interval_cases j <;>
      simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt, witness,
        List.getD_eq_getElem?_getD] <;> omega
