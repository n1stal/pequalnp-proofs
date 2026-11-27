import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_2352

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private def appendGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem appendGate_length (w : List Bool) (g : Gate) :
    (appendGate w g).length = w.length + 1 := by simp [appendGate]

private theorem old_appendGate (w : List Bool) (g : Gate) (i : Nat) (hi : i < w.length) :
    (appendGate w g).getD i false = w.getD i false := by
  simp only [appendGate, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem new_appendGate (w : List Bool) (g : Gate) :
    (appendGate w g).getD w.length false =
    g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [appendGate, List.getD_eq_getElem?_getD]

private theorem old_fold (gs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (gs.foldl appendGate w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by rw [appendGate_length]; omega)]
    exact old_appendGate _ _ _ hi

private theorem wire_at_gate (gs : List Gate) (j : Nat) (hj : j < gs.length)
    (w : List Bool) (h : ∀ i ∈ (gs[j]'hj).inputs, i < w.length + j) :
    (gs.foldl appendGate w).getD (w.length+j) false =
      (gs[j]'hj).op.eval ((gs[j]'hj).inputs.map fun i =>
        (gs.foldl appendGate w).getD i false) := by
  induction gs generalizing j w with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero, List.foldl_cons] at h ⊢
      rw [old_fold _ _ _ (by rw [appendGate_length]; omega), new_appendGate]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [old_fold _ _ _ (by rw [appendGate_length]; have := h i hi; omega)]
      exact (old_appendGate _ _ _ (h i hi)).symm
    | succ j =>
      simp only [List.getElem_cons_succ, List.foldl_cons] at h ⊢
      have hj' : j < gs.length := by simpa using hj
      have hadd : w.length + (j+1) = (appendGate w g).length + j := by
        rw [appendGate_length]
        omega
      rw [hadd]
      exact ih j hj' _ fun i hi => hadd ▸ h i hi

private theorem circuit_wire_at_gate (n : Nat) (C : Circuit) (hC : ReadsBack n C)
    (j : Nat) (hj : j < C.gates.length) (z : Fin n → Bool) :
    (C.wires (List.ofFn z)).getD (n+j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
        (C.wires (List.ofFn z)).getD i false) := by
  unfold Circuit.wires
  change (C.gates.foldl appendGate (List.ofFn z)).getD (n+j) false =
    (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      (C.gates.foldl appendGate (List.ofFn z)).getD i false)
  have hgate : gateAt C j = C.gates[j]'hj := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hgate]
  simpa only [List.length_ofFn] using
    wire_at_gate C.gates j hj (List.ofFn z) (by
      rw [List.length_ofFn]
      intro i hi
      apply hC _ hj i
      simpa only [hgate] using hi)

private theorem circuit_wire_or (n : Nat) (C : Circuit) (hC : ReadsBack n C)
    (z : Fin n → Bool) (a b : Nat)
    (h : Relation.ReflTransGen (fun ra rb => ra < rb ∧ ∃ rj,
      rb = n + rj ∧ rj < C.gates.length ∧ (gateAt C rj).op = GateOp.or ∧
      ra ∈ (gateAt C rj).inputs) a b) :
    (C.wires (List.ofFn z)).getD a false = true →
      (C.wires (List.ofFn z)).getD b false = true := by
  intro ha
  induction h with
  | refl => exact ha
  | tail _ hs ih =>
    obtain ⟨_, j, rfl, hj, hop, hin⟩ := hs
    rw [circuit_wire_at_gate n C hC j hj z, hop, GateOp.eval, List.any_eq_true]
    exact ⟨true, List.mem_map.mpr ⟨_, hin, ih⟩, rfl⟩

private theorem two_inputs (g : Gate) (hg : g.inputs.length = 2) :
    g.inputs = [g.inputs.getD 0 0, g.inputs.getD 1 0] := by
  rcases g with ⟨op, _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩⟩ <;> simp_all

end PEqualNP.Outside.L_meta_2352

open PEqualNP.Outside.L_meta_2352 PEqualNP.MetaComplexity.NestedCover

theorem PEqualNP.Outside.L_meta_2352 : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 n C → ∀ R : ℕ → ℕ → Prop, R = Relation.ReflTransGen (fun ra rb => ra < rb ∧ ∃ rj, rb = n + rj ∧ rj < C.gates.length ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt C rj).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ ra ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C rj).inputs) → ∀ T : ℕ → List (ℕ × ℕ) → Prop, T = (fun tt tL => ∀ Q : ℕ → List (ℕ × ℕ) → Prop, (∀ (qv qt : ℕ), qv < n → R qv qt → Q qt [(qt, qv)]) → (∀ (qj qt : ℕ) (qL1 qL2 : List (ℕ × ℕ)), qj < C.gates.length → (PEqualNP.MetaComplexity.NestedCover.gateAt C qj).op = PEqualNP.CircuitLowerBounds.GateOp.and → R (n + qj) qt → Q ((PEqualNP.MetaComplexity.NestedCover.gateAt C qj).inputs.getD 0 0) qL1 → Q ((PEqualNP.MetaComplexity.NestedCover.gateAt C qj).inputs.getD 1 0) qL2 → Q qt (qL1 ++ qL2)) → Q tt tL) → ∀ (top : ℕ) (L : List (ℕ × ℕ)) (z : Fin n → Bool), T top L → (∀ gv ∈ L, (C.wires (List.ofFn z)).getD (gv.1) false = true) → (C.wires (List.ofFn z)).getD (top) false = true := by
  intro n C hC R hR T hT top L z htree hleaf
  subst R
  subst T
  let val := fun i : Nat => (C.wires (List.ofFn z)).getD i false
  change (∀ gv ∈ L, val gv.1 = true) at hleaf
  change val top = true
  apply (htree (fun t xs => (∀ gv ∈ xs, val gv.1 = true) → val t = true) ?_ ?_) hleaf
  · intro v t _ _ ht
    exact ht (t,v) (by simp)
  · intro j t xs ys hj hand hpath hxs hys hleaves
    apply circuit_wire_or n C hC.2.1 z (n+j) t hpath
    have hx := hxs (fun gv hgv => hleaves gv (List.mem_append_left _ hgv))
    have hy := hys (fun gv hgv => hleaves gv (List.mem_append_right _ hgv))
    have hg : (gateAt C j).inputs.length = 2 := by
      apply hC.2.2
      unfold gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.getElem_mem hj
    have hgin := two_inputs (gateAt C j) hg
    change (C.wires (List.ofFn z)).getD (n+j) false = true
    rw [circuit_wire_at_gate n C hC.2.1 j hj z, hand, hgin]
    change (val ((gateAt C j).inputs.getD 0 0) && (val ((gateAt C j).inputs.getD 1 0) && true)) = true
    simp only [hx, hy, Bool.and_true]
