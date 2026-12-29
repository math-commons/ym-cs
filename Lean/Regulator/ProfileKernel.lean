import ProfileBasis
import OrderedVariation
/-! Uniform localization under testing by arbitrary localized columns. -/
set_option autoImplicit false
open Filter Topology Finset Metric Real
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Variation
variable {I J : Type} {X : I → Type} [∀ i, PseudoMetricSpace (X i)]
    {A B C : ∀ i, Set (X i)} {f g h : I → ℝ} {r s K L : ℝ}
variable {Y : I → Type} {p : ∀ i, Y i → X i} {F G : ∀ i, Y i → ℝ}
variable {E : I → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, Fintype (Y i)] [∀ i, Finite (X i)]
    {P : ∀ i, E i → Y i → ℝ} {U : ∀ i, Y i → E i} {v w z t : ∀ i, E i}
    {S D : ∀ i, Set (X i)}
set_option maxHeartbeats 450000

theorem Frame.two (d₀ : Frame p P U) {H : ∀ i, E i →L[ℝ] E i →L[ℝ] ℝ}
    (f0 : Local A p (fun i => P i (v i))) (e0 : ∀ i, (A i).Nonempty)
    (f1 : Local B p (fun i => P i (w i))) (e1 : ∀ i, (B i).Nonempty)
    (g : ∀ (J : Type) (u : J → I) (a b : ∀ j, Y (u j)),
      Tight (fun j => insert (p (u j) (a j)) (insert (p (u j) (b j)) (S (u j))))
        (fun j => H (u j) (U (u j) (a j)) (U (u j) (b j)))) :
    Tight (fun i => A i ∪ (B i ∪ (S i))) (fun i => H i (v i) (w i)) := by
  have h : Local (fun i => B i ∪ (S i)) p
      (fun i y => H i (U i y) (w i)) := by
    intro J u a
    have m := (d₀.pull u).test (S := fun j => insert (p (u j) (a j)) (S (u j)))
      (H := fun j => H (u j) (U (u j) (a j)))
      (f1.pull u) (fun j => e1 (u j))
      (by
        intro T r b
        have q := g T (u ∘ r) (fun j => a (r j)) b
        apply q.shrink
        intro j x hx
        rcases hx with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (h)))
    simpa only [Set.union_insert] using m
  apply (f0.contract h d₀.count e0).by_eq
  intro i
  have q := congrArg (fun x => H i x (w i)) (d₀.expand i (v i))
  simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] using q.symm

theorem Frame.three (d₀ : Frame p P U) {H : ∀ i, E i →L[ℝ] E i →L[ℝ] E i →L[ℝ] ℝ}
    (f0 : Local A p (fun i => P i (v i))) (e0 : ∀ i, (A i).Nonempty)
    (f1 : Local B p (fun i => P i (w i))) (e1 : ∀ i, (B i).Nonempty)
    (f2 : Local C p (fun i => P i (z i))) (e2 : ∀ i, (C i).Nonempty)
    (g : ∀ (J : Type) (u : J → I) (a b c : ∀ j, Y (u j)),
      Tight (fun j => insert (p (u j) (a j)) (insert (p (u j) (b j)) (insert (p (u j) (c j)) (S (u j)))))
        (fun j => H (u j) (U (u j) (a j)) (U (u j) (b j)) (U (u j) (c j)))) :
    Tight (fun i => A i ∪ (B i ∪ (C i ∪ (S i)))) (fun i => H i (v i) (w i) (z i)) := by
  have h : Local (fun i => B i ∪ (C i ∪ (S i))) p
      (fun i y => H i (U i y) (w i) (z i)) := by
    intro J u a
    have m := (d₀.pull u).two (S := fun j => insert (p (u j) (a j)) (S (u j)))
      (H := fun j => H (u j) (U (u j) (a j)))
      (f1.pull u) (fun j => e1 (u j))
      (f2.pull u) (fun j => e2 (u j))
      (by
        intro T r b c
        have q := g T (u ∘ r) (fun j => a (r j)) b c
        apply q.shrink
        intro j x hx
        rcases hx with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (h))))
    simpa only [Set.union_insert] using m
  apply (f0.contract h d₀.count e0).by_eq
  intro i
  have q := congrArg (fun x => H i x (w i) (z i)) (d₀.expand i (v i))
  simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] using q.symm

theorem Frame.four (d₀ : Frame p P U) {Q : ∀ i, E i → ℝ}
    (f0 : Local A p (fun i => P i (v i))) (e0 : ∀ i, (A i).Nonempty)
    (f1 : Local B p (fun i => P i (w i))) (e1 : ∀ i, (B i).Nonempty)
    (f2 : Local C p (fun i => P i (z i))) (e2 : ∀ i, (C i).Nonempty)
    (f3 : Local D p (fun i => P i (t i))) (e3 : ∀ i, (D i).Nonempty)
    (g : ∀ (J : Type) (u : J → I) (a b c d : ∀ j, Y (u j)),
      Tight (fun j => insert (p (u j) (a j)) (insert (p (u j) (b j)) (insert (p (u j) (c j)) (insert (p (u j) (d j)) (S (u j))))))
        (fun j => D₄ (Q (u j)) 0 (U (u j) (a j)) (U (u j) (b j)) (U (u j) (c j)) (U (u j) (d j)))) :
    Tight (fun i => A i ∪ (B i ∪ (C i ∪ (D i ∪ (S i))))) (fun i => D₄ (Q i) 0 (v i) (w i) (z i) (t i)) := by
  have h : Local (fun i => B i ∪ (C i ∪ (D i ∪ (S i)))) p
      (fun i y => D₄ (Q i) 0 (U i y) (w i) (z i) (t i)) := by
    intro J u a
    have m := (d₀.pull u).three (S := fun j => insert (p (u j) (a j)) (S (u j)))
      (H := fun j => D₄ (Q (u j)) 0 (U (u j) (a j)))
      (f1.pull u) (fun j => e1 (u j))
      (f2.pull u) (fun j => e2 (u j))
      (f3.pull u) (fun j => e3 (u j))
      (by
        intro T r b c d
        have q := g T (u ∘ r) (fun j => a (r j)) b c d
        apply q.shrink
        intro j x hx
        rcases hx with h | h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (h)))))
    simpa only [Set.union_insert] using m
  apply (f0.contract h d₀.count e0).by_eq
  intro i
  have q := congrArg (fun x => D₄ (Q i) 0 x (w i) (z i) (t i)) (d₀.expand i (v i))
  simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] using q.symm

end YMCS.Variation
end
