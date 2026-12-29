import WilsonSpacePlaceSmall
/-!
# Exact equivalence of tightness with invisibility of infinitesimal shifts
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked



variable {A : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    {K : ∀ i, A i → ℂ} {e v : ∀ i, A i} {L P : ℕ → ℝ}
    {m n : ℕ → ℤ}


def Invisible (K : ∀ i, A i → ℂ) (e : ∀ i, A i) (L : ℕ → ℝ) :=
  ∀ (f : ℕ → ℕ), Tendsto f atTop atTop → ∀ m : ℕ → ℤ,
    Tendsto (fun i => (m i:ℝ)/L (f i)) atTop (𝓝 0) →
      Tendsto (fun i => loss (K (f i)) (m i • e (f i))) atTop (𝓝 0)

omit [∀ i, Fintype (A i)] in
theorem Invisible.steps (h : Invisible K e L) (l : ∀ i, 0 < L i) : Steps K e L := by
  intro ε p
  by_contra r
  have b (n : ℕ) : ∃ i : ℕ, n ≤ i ∧ ∃ j : ℤ,
      |(j:ℝ)| ≤ 1/((n:ℝ)+1) * L i ∧ ε < loss (K i) (j • e i) := by
    by_contra! a
    exact r ⟨1/((n:ℝ)+1),by positivity, (eventually_ge_atTop n).mono fun i v => a i v⟩
  choose f u m s y using b
  have c := h f (tendsto_atTop_mono u tendsto_id) m
  have d : Tendsto (fun i => (m i:ℝ)/L (f i)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro i
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (l _)]
    exact (div_le_iff₀ (l _)).mpr (s i)
  exact p.not_ge (ge_of_tendsto' (c d) (fun i => (y i).le))

theorem invisible_iff (z : BoundedPower K) (l : ∀ i, 0 < L i) :
    Invisible K e L ↔ Tight K e L := by
  rw [tight_iff z l]
  refine ⟨fun h => h.steps l,?_⟩
  intro h f d m b
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨δ,c,w⟩ := h (ε/2) (by positivity)
  have a := b.abs
  rw [abs_zero] at a
  filter_upwards [d.eventually w,d.eventually z.pos,a.eventually (gt_mem_nhds c)] with i u y r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (loss_bounds y _).1]
  rw [abs_div,abs_of_pos (l _)] at r
  exact (u _ ((div_lt_iff₀ (l _)).mp r).le).trans_lt (half_lt_self p)

#print axioms Invisible
#print axioms Invisible.steps
#print axioms invisible_iff
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
