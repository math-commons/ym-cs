import WilsonSpaceCompactPatch
/-!
# A compactness test for uniformity over all mesh sites and all interior dates
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked



variable {B : Type} [MetricSpace B] {M : ℕ → Type}
    (F : ∀ i, M i → B) {x : B} {d : ℕ → ℕ}


theorem sample_uniform (G : ∀ i, M i → ℝ) {s : Set B} (c : IsCompact s)
    (a : ∀ x ∈ s, ∃ v : ∀ i, M i, Tendsto (fun i => F i (v i)) atTop (𝓝 x))
    (e : ∀ x ∈ s, ∀ v : ∀ i, M i, Tendsto (fun i => F i (v i)) atTop (𝓝 x) →
      Tendsto (fun i => G i (v i)) atTop (𝓝 0))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y : M i, F i y ∈ s → G i y ≤ ε := by
  by_contra h
  have j : ∃ᶠ i in atTop, ∃ y : M i, F i y ∈ s ∧ ε < G i y := by
    simpa [not_eventually,frequently_atTop] using h
  obtain ⟨d,f,h₀⟩ := extraction_of_frequently_atTop j
  choose y b r using h₀
  obtain ⟨x,t,q,m,g⟩ := c.tendsto_subseq (x:=fun i => F (d i) (y i)) b
  obtain ⟨v,u⟩ := a x t
  obtain ⟨z,k,l⟩ := fill_sample F (f.comp m) (fun i => y (q i)) g v u
  have o := ((e x t z k).comp (f.comp m).tendsto_atTop).eventually (gt_mem_nhds p)
  obtain ⟨i,i₀⟩ := o.exists
  change G (d (q i)) (z ((d ∘ q) i)) < ε at i₀
  rw [l] at i₀
  exact (r (q i)).not_ge i₀.le

#print axioms sample_uniform
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
