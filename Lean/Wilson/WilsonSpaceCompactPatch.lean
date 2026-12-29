import WilsonSpaceLossPeriod
/-!
# Extending spatial and temporal sampling from a convergent subsequence
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked



variable {B : Type} [MetricSpace B] {M : ℕ → Type}
    (F : ∀ i, M i → B) {x : B} {d : ℕ → ℕ}


theorem fill_sample (c : StrictMono d) (w : ∀ i, M (d i))
    (h : Tendsto (fun i => F (d i) (w i)) atTop (𝓝 x))
    (v : ∀ i, M i) (a : Tendsto (fun i => F i (v i)) atTop (𝓝 x)) :
    ∃ z : ∀ i, M i, Tendsto (fun i => F i (z i)) atTop (𝓝 x) ∧ ∀ i, z (d i) = w i := by
  let z : ∀ i, M i := fun i =>
    if b : ∃ n, d n = i then b.choose_spec ▸ w b.choose else v i
  have e (i : ℕ) : z (d i) = w i := by
    have b : ∃ n, d n = d i := ⟨i,rfl⟩
    unfold z
    rw [dif_pos b]
    have j {a b : ℕ} (e : d a = d b) : (e ▸ w a : M (d b)) = w b := by
      obtain rfl := c.injective e
      rfl
    exact j b.choose_spec
  refine ⟨z,?_,e⟩
  rw [Metric.tendsto_nhds]
  intro ε p
  obtain ⟨n,q⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h ε p)
  filter_upwards [eventually_ge_atTop (d n),Metric.tendsto_nhds.mp a ε p] with i b r
  by_cases g : ∃ n, d n = i
  · obtain ⟨j,rfl⟩ := g
    rw [e]
    exact q j (c.le_iff_le.mp b)
  rw [show z i = v i by unfold z; rw [dif_neg g]]
  exact r

#print axioms fill_sample
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
