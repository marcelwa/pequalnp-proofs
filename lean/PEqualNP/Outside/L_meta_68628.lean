import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68628 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41698068416 (6 * i.val + j.val)) C) := by
  let witness : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [6, 10]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.or, [9, 12]⟩,
      ⟨.or, [13, 14]⟩,
      ⟨.and, [1, 15]⟩,
      ⟨.and, [2, 11]⟩,
      ⟨.and, [3, 14]⟩,
      ⟨.or, [8, 11]⟩,
      ⟨.or, [19, 12]⟩,
      ⟨.and, [4, 20]⟩,
      ⟨.or, [11, 13]⟩,
      ⟨.and, [5, 22]⟩,
      ⟨.or, [16, 17]⟩,
      ⟨.or, [24, 18]⟩,
      ⟨.or, [25, 21]⟩,
      ⟨.or, [26, 23]⟩], 27⟩
  refine ⟨witness, ?_, ?_, by decide, by decide⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj i hi
    change j < 16 at hj
    interval_cases j <;>
      simp_all [PEqualNP.MetaComplexity.NestedCover.gateAt, witness,
        List.getD_eq_getElem?_getD] <;> omega
