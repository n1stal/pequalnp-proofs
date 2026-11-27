import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Sum

open scoped BigOperators

theorem PEqualNP.Outside.L_meta_452 :
    ∀ (k m : ℕ) (r : Fin k → (Fin m → ℚ)),
    (∀ i, r i ≠ 0) →
    (∃ j : Fin k, r j ∈ Submodule.span ℚ (r '' {l | l ≠ j})) →
    Nat.card {i : Fin k // r i ∉ Submodule.span ℚ (r '' {j | j ≠ i})} + 1 ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range r)) := by
  classical
  intro k m r hr ⟨j, hj⟩
  let E := {i : Fin k // r i ∉ Submodule.span ℚ (r '' {j | j ≠ i})}
  let v : E ⊕ Unit → (Fin m → ℚ) := Sum.elim (fun e => r e.1) (fun _ => r j)
  have je (e : E) : j ≠ e.1 := by
    intro h
    exact e.2 (h ▸ hj)
  have hi : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hz
    have essential_zero (e : E) : g (.inl e) = 0 := by
      let S := Submodule.span ℚ (r '' {l | l ≠ e.1})
      let remaining := Finset.univ.erase (Sum.inl e : E ⊕ Unit)
      have memRemaining : (∑ i ∈ remaining, g i • v i) ∈ S := by
        apply Submodule.sum_mem
        intro i hi
        apply Submodule.smul_mem
        apply Submodule.subset_span
        cases i with
        | inl d =>
            refine ⟨d.val, ?_, rfl⟩
            intro h
            have hde : d = e := Subtype.ext h
            subst d
            exact (Finset.mem_erase.mp hi).1 rfl
        | inr u => exact ⟨j, je e, rfl⟩
      have eqAdd :
          (∑ i ∈ remaining, g i • v i) + g (Sum.inl e) • v (Sum.inl e) = 0 :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ _)).trans hz
      have hneg : g (Sum.inl e) • v (Sum.inl e) = -(∑ i ∈ remaining, g i • v i) :=
        eq_neg_of_add_eq_zero_right eqAdd
      have hm : g (.inl e) • r e.val ∈ S := by
        change g (.inl e) • v (.inl e) ∈ S
        rw [hneg]
        exact S.neg_mem memRemaining
      by_contra hne
      exact e.2 ((S.smul_mem_iff hne).mp hm)
    intro i
    cases i with
    | inl e => exact essential_zero e
    | inr u =>
        cases u
        have hs : (∑ e : E, g (.inl e) • v (.inl e)) = 0 := by simp [essential_zero]
        have hjzero : g (.inr ()) • r j = 0 := by
          rw [Fintype.sum_sum_type, hs] at hz
          simpa [v] using hz
        exact (smul_eq_zero.mp hjzero).resolve_right (hr j)
  have sub : Submodule.span ℚ (Set.range v) ≤ Submodule.span ℚ (Set.range r) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl e => exact ⟨e.1, rfl⟩
    | inr _ => exact ⟨j, rfl⟩
  have hc := Submodule.finrank_mono sub
  rw [finrank_span_eq_card hi, Fintype.card_sum, Fintype.card_unit,
    ← Nat.card_eq_fintype_card] at hc
  exact hc
