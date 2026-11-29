import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80094 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66622314878 (6 * i.val + j.val)) C) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [8, 11]⟩,
      ⟨.or, [9, 10]⟩,
      ⟨.or, [12, 13]⟩,
      ⟨.or, [0, 5]⟩,
      ⟨.or, [7, 14]⟩,
      ⟨.and, [15, 16]⟩,
      ⟨.or, [6, 12]⟩,
      ⟨.and, [1, 18]⟩,
      ⟨.or, [6, 14]⟩,
      ⟨.and, [2, 20]⟩,
      ⟨.and, [4, 7]⟩,
      ⟨.or, [3, 17]⟩,
      ⟨.or, [23, 19]⟩,
      ⟨.or, [24, 21]⟩,
      ⟨.or, [25, 22]⟩], 26⟩
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj i hi
    change j < 15 at hj
    interval_cases j <;>
      simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt, witness,
        List.getD_eq_getElem?_getD] <;> omega
