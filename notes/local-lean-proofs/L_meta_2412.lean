import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_2412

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

private theorem transversal : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 n C → ∀ R : ℕ → ℕ → Prop, R = Relation.ReflTransGen (fun ra rb => ra < rb ∧ ∃ rj, rb = n + rj ∧ rj < C.gates.length ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt C rj).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ ra ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C rj).inputs) → ∀ T : ℕ → List (ℕ × ℕ) → Prop, T = (fun tt tL => ∀ Q : ℕ → List (ℕ × ℕ) → Prop, (∀ (qv qt : ℕ), qv < n → R qv qt → Q qt [(qt, qv)]) → (∀ (qj qt : ℕ) (qL1 qL2 : List (ℕ × ℕ)), qj < C.gates.length → (PEqualNP.MetaComplexity.NestedCover.gateAt C qj).op = PEqualNP.CircuitLowerBounds.GateOp.and → R (n + qj) qt → Q ((PEqualNP.MetaComplexity.NestedCover.gateAt C qj).inputs.getD 0 0) qL1 → Q ((PEqualNP.MetaComplexity.NestedCover.gateAt C qj).inputs.getD 1 0) qL2 → Q qt (qL1 ++ qL2)) → Q tt tL) → ∀ (top : ℕ) (L : List (ℕ × ℕ)) (z : Fin n → Bool), T top L → (∀ gv ∈ L, (C.wires (List.ofFn z)).getD (gv.1) false = true) → (C.wires (List.ofFn z)).getD (top) false = true := by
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

private theorem input_wire (n : ℕ) (C : Circuit) (z : Fin n → Bool) (i : Fin n) :
    (C.wires (List.ofFn z)).getD i.val false = z i := by
  change (C.gates.foldl appendGate (List.ofFn z)).getD i.val false = z i
  rw [old_fold _ _ _ (by rw [List.length_ofFn]; exact i.isLt)]
  simp [List.getD_eq_getElem?_getD]

private theorem members_eq_of_filter_length_le_one {α : Type} (f : α → Bool) (L : List α)
    (h : (L.filter f).length ≤ 1) {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    (hfa : f a = true) (hfb : f b = true) : a = b := by
  have ha' : a ∈ L.filter f := List.mem_filter.mpr ⟨ha, hfa⟩
  have hb' : b ∈ L.filter f := List.mem_filter.mpr ⟨hb, hfb⟩
  cases hL : L.filter f with
  | nil => simp [hL] at ha'
  | cons q qs =>
    cases qs with
    | nil =>
      have ea : a = q := by simpa [hL] using ha'
      have eb : b = q := by simpa [hL] using hb'
      exact ea.trans eb.symm
    | cons r rs => simp [hL] at h

end PEqualNP.Outside.L_meta_2412

open PEqualNP.Outside.L_meta_2412 PEqualNP.MetaComplexity.NestedCover

theorem PEqualNP.Outside.L_meta_2412 : ∀ (n N M : ℕ) (pw : Fin N → ℕ) (lw : Fin M → ℕ) (I : Fin N → Fin M → Prop) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 n C → Function.Injective pw → Function.Injective lw → (∀ (p1 : Fin N) (l1 : Fin M), pw p1 ≠ lw l1) → (∀ p2 : Fin N, pw p2 < n) → (∀ l2 : Fin M, lw l2 < n) → ∀ R : ℕ → ℕ → Prop, R = Relation.ReflTransGen (fun ra rb => ra < rb ∧ ∃ rj, rb = n + rj ∧ rj < C.gates.length ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt C rj).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ ra ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C rj).inputs) → ∀ T : ℕ → List (ℕ × ℕ) → Prop, T = (fun tt tL => ∀ Q : ℕ → List (ℕ × ℕ) → Prop, (∀ (qv qt : ℕ), qv < n → R qv qt → Q qt [(qt, qv)]) → (∀ (qj qt : ℕ) (qL1 qL2 : List (ℕ × ℕ)), qj < C.gates.length → (PEqualNP.MetaComplexity.NestedCover.gateAt C qj).op = PEqualNP.CircuitLowerBounds.GateOp.and → R (n + qj) qt → Q ((PEqualNP.MetaComplexity.NestedCover.gateAt C qj).inputs.getD 0 0) qL1 → Q ((PEqualNP.MetaComplexity.NestedCover.gateAt C qj).inputs.getD 1 0) qL2 → Q qt (qL1 ++ qL2)) → Q tt tL) → ∀ (p : Fin N) (l : Fin M) (top : ℕ) (L : List (ℕ × ℕ)), I p l → T top L → (∀ gv ∈ L, gv.2 = pw p ∨ gv.2 = lw l) → (L.filter (fun e1 => decide (e1.2 = pw p))).length ≤ 1 → (∀ gx ∈ L, gx.2 = pw p → ∃ q : Fin N, R (pw q) gx.1 ∧ ¬ I q l) → (∀ pz0 : Fin N, ¬ I pz0 l → ∃ (P0 : Finset (Fin N)) (Y0 : Finset (Fin M)), P0.card ≤ 1 ∧ Y0.card ≤ 2 ∧ (∀ a0 ∈ insert pz0 P0, ∀ m0 ∈ Y0, ¬ I a0 m0) ∧ (C.wires (List.ofFn (fun k0 : Fin n => decide (k0.val ∈ P0.image pw ∪ Y0.image lw)))).getD (top) false = true) := by
  classical
  intro n N M pw lw I C hC _ _ _ hpw hlw R hR T hT p l top L _ htree htype hcount hshadow pz0 hpz0
  have hor (z : Fin n → Bool) (a b : ℕ) (hab : R a b)
      (htrue : (C.wires (List.ofFn z)).getD a false = true) :
      (C.wires (List.ofFn z)).getD b false = true :=
    circuit_wire_or n C hC.2.1 z a b (hR ▸ hab) htrue
  have hleaf (P : Finset (Fin N))
      (hpoint : ∀ gv ∈ L, gv.2 = pw p → ∃ q ∈ P, R (pw q) gv.1) :
      (C.wires (List.ofFn (fun k : Fin n => decide (k.val ∈ P.image pw ∪ ({l} : Finset (Fin M)).image lw)))).getD top false = true := by
    apply transversal n C hC R hR T hT top L _ htree
    intro gv hgv
    rcases htype gv hgv with he | he
    · obtain ⟨q, hq, hrel⟩ := hpoint gv hgv he
      apply hor _ (pw q) gv.1 hrel
      rw [input_wire n C _ (⟨pw q, hpw q⟩ : Fin n)]
      simpa only [decide_eq_true_eq] using
        (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨q, hq, rfl⟩)) :
          pw q ∈ P.image pw ∪ ({l} : Finset (Fin M)).image lw)
    · have hrel : R (lw l) gv.1 := by
        -- A singleton leaf tuple retains the OR path from its named input.
        have hpaths : ∀ gv ∈ L, R gv.2 gv.1 := by
          subst T
          apply htree (fun _ xs => ∀ a ∈ xs, R a.2 a.1)
          · intro v t _ hvt a ha
            have heq : a = (t,v) := List.mem_singleton.mp ha
            simpa only [heq] using hvt
          · intro j t xs ys _ _ _ hx hy a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hx a ha
            · exact hy a ha
        simpa only [he] using hpaths gv hgv
      apply hor _ (lw l) gv.1 hrel
      rw [input_wire n C _ (⟨lw l, hlw l⟩ : Fin n)]
      simpa only [decide_eq_true_eq] using
        (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨l, Finset.mem_singleton_self l, rfl⟩)) :
          lw l ∈ P.image pw ∪ ({l} : Finset (Fin M)).image lw)
  by_cases hex : ∃ gv ∈ L, gv.2 = pw p
  · obtain ⟨gv, hgv, hp⟩ := hex
    obtain ⟨q, hq, hnq⟩ := hshadow gv hgv hp
    refine ⟨{q}, {l}, by simp, by simp, ?_, ?_⟩
    · intro a ha m hm
      have hme : m = l := Finset.mem_singleton.mp hm
      subst m
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hpz0
      · have heq := Finset.mem_singleton.mp ha
        subst a
        exact hnq
    · apply hleaf
      intro e he hep
      have heq : e = gv := members_eq_of_filter_length_le_one
        (fun e : ℕ × ℕ => decide (e.2 = pw p)) L hcount he hgv
        (by simpa only [decide_eq_true_eq]) (by simpa only [decide_eq_true_eq])
      exact ⟨q, Finset.mem_singleton_self q, by simpa only [heq] using hq⟩
  · refine ⟨∅, {l}, by simp, by simp, ?_, ?_⟩
    · intro a ha m hm
      have hae : a = pz0 := by simpa using ha
      have hme : m = l := Finset.mem_singleton.mp hm
      simpa only [hae, hme] using hpz0
    · apply hleaf
      intro e he hep
      exact (hex ⟨e, he, hep⟩).elim
