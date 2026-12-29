import WindowSlab
/-! Averaging over a time interval charges each contact lag at most twice per date. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}

variable {m : ℕ}

def delay (x y : Fin m) := (x.val-y.val)+(y.val-x.val)

lemma row_bound (f : ℕ → ℝ) (p : ∀ j, 0 ≤ f j) (x : Fin m) :
    ∑ y : Fin m, f (delay x y) ≤ 2 * ∑ j ∈ range m, f j := by
  let A := univ.filter fun y : Fin m => y ≤ x
  let B := univ.filter fun y : Fin m => ¬ y ≤ x
  have part (s : Finset (Fin m)) (u : Set.InjOn (delay x) s) :
      ∑ y ∈ s, f (delay x y) ≤ ∑ j ∈ range m, f j := by
    rw [← sum_image u]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => p j)
    intro j a
    obtain ⟨y,_,rfl⟩ := mem_image.mp a
    rw [mem_range,delay]
    omega
  have a : Set.InjOn (delay x) A := by
    intro y y₁ z z₁ e
    have s := (mem_filter.mp y₁).2
    have t := (mem_filter.mp z₁).2
    unfold delay at e
    omega
  have b : Set.InjOn (delay x) B := by
    intro y y₁ z z₁ e
    have s := (mem_filter.mp y₁).2
    have t := (mem_filter.mp z₁).2
    unfold delay at e
    omega
  rw [two_mul,← sum_filter_add_sum_filter_not univ (fun y : Fin m => y ≤ x)]
  exact add_le_add (part _ a) (part _ b)

lemma twice (f : ℕ → ℝ) (p : ∀ j, 0 ≤ f j) (G : Fin m → Fin m → ℂ)
    (q : ∀ x y, ‖G x y‖ ≤ f (delay x y)) :
    ‖∑ x, ∑ y, G x y‖ ≤ (m:ℝ) * (2 * ∑ j ∈ range m, f j) := by
  refine (norm_sum_le _ _).trans ?_
  have r := sum_le_sum (s:=univ) fun (x : Fin m) _ =>
    (norm_sum_le _ _).trans ((sum_le_sum (fun y _ => q x y)).trans (row_bound f p x))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using r

#print axioms row_bound
#print axioms twice

end YMCS.Torus.WilsonLoop.Time.Separation

