import WilsonSpacePlaceTail
/-!
# No loss at vanishing offsets under tightness of dimensionless momentum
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


theorem Tight.control (h : Tight K e L) (z : BoundedPower K) (l : ∀ i, 0 < L i)
    {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
      ∀ j : ℤ, |(j:ℝ)| ≤ δ * L i → mileage (K i) (j • e i) ≤ ε := by
  obtain ⟨R,d,w⟩ := h (ε/4) (by positivity)
  obtain ⟨M,g,b⟩ := z.budget
  refine ⟨(ε/2)/(R*M),by positivity,?_⟩
  filter_upwards [w,b,z.pos] with i u v a
  intro j t
  refine (mileage_price a (e i) (l i) d.le j).trans ?_
  have f := (div_le_iff₀ (l i)).mpr t
  have l₀ := l i
  have r : |(j:ℝ)| / L i * R * (K i 0).re ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left v (by positivity)).trans ?_
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp f
  linarith only [r,u]

theorem tight_iff (z : BoundedPower K) (l : ∀ i, 0 < L i) :
    Tight K e L ↔ Steps K e L := by
  refine ⟨?_,fun h => h.tight z.pos l⟩
  intro h ε p
  obtain ⟨δ,d,w⟩ := h.control z l p
  refine ⟨δ,d,?_⟩
  filter_upwards [w,z.pos] with i t a
  intro j u
  exact (loss_bounds a _).2.trans (t j u)

theorem Tight.vanish (h : Tight K e L) (z : BoundedPower K) (l : ∀ i, 0 < L i)
    (b : Tendsto (fun i => (m i:ℝ)/L i) atTop (𝓝 0)) :
    Tendsto (fun i => mileage (K i) (m i • e i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε p
  obtain ⟨δ,d,w⟩ := h.control z l (half_pos p)
  have a := b.abs
  rw [abs_zero] at a
  filter_upwards [w,z.pos,a.eventually (gt_mem_nhds d)] with i u y r
  have c := (loss_bounds y (m i • e i))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (c.1.trans c.2)]
  rw [abs_div,abs_of_pos (l i)] at r
  exact (u _ ((div_lt_iff₀ (l i)).mp r).le).trans_lt (half_lt_self p)

#print axioms Tight.control
#print axioms tight_iff
#print axioms Tight.vanish
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
