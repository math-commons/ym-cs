import ProfileSum
/-! Norms on a finite fibre and a bounded movement of the marked site. -/
set_option autoImplicit false
open Filter Topology Finset Metric Real
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Variation
variable {I J : Type} {X : I → Type} [∀ i, PseudoMetricSpace (X i)]
    {A B C : ∀ i, Set (X i)} {f g h : I → ℝ} {r s K L : ℝ}

lemma Tight.abs (a : Tight A f) : Tight A (fun i => |f i|) := by
  obtain ⟨r,K,d,k,p⟩ := a
  exact ⟨r,K,d,k,fun i => by rw [abs_abs]; exact p i⟩

variable [∀ i, Finite (X i)]

lemma Tight.dom (a : Tight A f) (p : ∀ i, |g i| ≤ f i) : Tight A g :=
  a.mono (fun i => (p i).trans (le_abs_self _)) (fun _ => Set.Subset.rfl)

lemma Tight.move {x y : ∀ i, X i} {R : ℝ}
    (a : Tight (fun i => insert (y i) (A i)) f) (p : ∀ i, dist (y i) (x i) ≤ R) :
    Tight (fun i => insert (x i) (A i)) f := by
  apply a.shift (R := R)
  intro i
  let S := insert (y i) (A i)
  have h : insert (x i) (A i) ⊆ S ∪ {y i,x i} := by
    rintro _ (g|g)
    · exact Or.inr (Or.inr g)
    · exact Or.inl (Or.inr g)
  exact (diam_mono h (Set.toFinite _).isBounded).trans
    ((diam_union' ⟨y i,Or.inl rfl,Or.inl rfl⟩).trans
      (add_le_add le_rfl (by rw [diam_pair]; exact p i)))

lemma Tight.pi {Z : Type} [Fintype Z] [Nonempty Z] {v : I → Z → ℝ}
    (a : ∀ k : I → Z, Tight A (fun i => v i (k i))) :
    Tight A (fun i => ‖v i‖) := by
  have m (i : I) : ∃ k, ‖v i‖ ≤ |v i k| := by
    obtain ⟨k,_,e⟩ := exists_max_image univ (fun k => |v i k|) univ_nonempty
    exact ⟨k,(pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun j => e _ (mem_univ j))⟩
  choose k h using m
  exact (a k).abs.dom (fun i => by rw [abs_of_nonneg (norm_nonneg _)]; exact h i)

lemma Tight.touch {x : ∀ i, X i}
    (a : Tight (fun i => insert (x i) (A i)) f)
    (b : Tight (fun i => insert (x i) (B i)) g) :
    Tight (fun i => insert (x i) (A i ∪ B i)) (fun i => f i * g i) := by
  refine a.merge b (fun i => ⟨x i,Or.inl rfl,Or.inl rfl⟩) ?_
  rintro i _ (u | (u | u))
  · exact Or.inl (Or.inl u)
  · exact Or.inl (Or.inr u)
  · exact Or.inr (Or.inr u)

end YMCS.Variation
end
