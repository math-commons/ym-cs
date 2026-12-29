import DoubleVariation
set_option autoImplicit false
open Filter Finset
open scoped Topology
namespace YMCS.HighForm
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {A : E →ₗ[ℝ] E} {B : F →ₗ[ℝ] F} {f : E → ℝ} {g : F → ℝ}

variable {L : E →ₗ[ℝ] F} {S : F →ₗ[ℝ] F}

/-- Compare the actual second variations in the displaced tree slices.
No equivariance of a particular choice of eigenvectors is needed. -/
theorem restricted (j : Second f A) (k : Second g B) (d : ℝ)
    (a : ∀ᶠ x in 𝓝 0, g (L x) = d*f x) (x : E) :
    inner ℝ (B (L x)) (L x) = d*inner ℝ (A x) x := by
  have t : Tendsto (fun u : ℝ => u • x) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({(0:ℝ)}ᶜ)) ((continuous_id.smul (continuous_const (y := x))).tendsto 0))
  have w : g 0 = d*f 0 := by simpa using a.self_of_nhds
  apply tendsto_nhds_unique (k (L x))
  refine ((j x).const_mul d).congr' ?_
  filter_upwards [t.eventually a] with u hu
  rw [map_smul] at hu
  rw [hu,w]
  ring

theorem DoubleChart.hessian (r : DoubleChart L S)
    (a : ∀ᶠ x in 𝓝 0, g (L x) = 2*f x) (b : ∀ᶠ y in 𝓝 0, g (S y) = g y)
    (h : A.IsSymmetric) (w : B.IsSymmetric)
    (j : Second f A) (k : Second g B) (x : E) : B (L x) = L (A x) := by
  have t := restricted j k 2 a
  have u := restricted k k 1 (L := S) (by simpa using b)
  have e (y : F) : inner ℝ (B (L x)) y = inner ℝ (L (A x)) y := by
    have p := u (L x + y)
    rw [map_add,r.fix,expand w,expand w,u y] at p
    obtain ⟨z,hz⟩ := r.span y
    have q := t (x+z)
    rw [map_add,expand w,expand h,t x,t z] at q
    have v := r.twice (A x) z
    rw [hz,inner_add_right,r.adj] at v
    rw [hz,inner_add_right] at q
    linarith only [p,q,v]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [inner_sub_left,e,sub_self]

theorem functions [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : A.IsSymmetric) (k : B.IsSymmetric) (φ : ℝ → ℝ)
    (e : ∀ x, B (L x) = L (A x)) (x : E) :
    applyReal k φ (L x) = L (applyReal h φ x) := by
  let b := h.eigenvectorBasis rfl
  have one (i) : applyReal k φ (L (b i)) = L (applyReal h φ (b i)) := by
    have t : A (b i) = h.eigenvalues rfl i • b i := h.apply_eigenvectorBasis _ i
    rw [on_vector h φ t,map_smul]
    exact on_vector k φ (by rw [e,t,map_smul])
  rw [← b.sum_repr x]
  simp only [map_sum,map_smul,one]

end
end YMCS.HighForm
