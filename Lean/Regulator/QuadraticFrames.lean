import RealSpectrum

open Filter Finset
open scoped Topology
namespace YMCS.HighForm
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

def Second (F : E → ℝ) (A : E →ₗ[ℝ] E) :=
  ∀ x, Tendsto (fun t : ℝ => 2*(F (t • x) - F 0)/t^2)
    (𝓝[≠] 0) (𝓝 (inner ℝ (A x) x))

variable {F G : E → ℝ} {R : E ≃ₗᵢ[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem quadratic (f : Second F A) (g : Second G B)
    (e : ∀ᶠ x in 𝓝 0, G (R x) = F x) (x : E) :
    inner ℝ (B (R x)) (R x) = inner ℝ (A x) x := by
  have h : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({(0:ℝ)}ᶜ)) ((continuous_id.smul (continuous_const (y := x))).tendsto 0))
  have z : G 0 = F 0 := by simpa using e.self_of_nhds
  apply tendsto_nhds_unique (g (R x))
  refine (f x).congr' ?_
  filter_upwards [h.eventually e] with t ht
  rw [← map_smul,ht,z]

omit [FiniteDimensional ℝ E] in
lemma expand (h : A.IsSymmetric) (x y : E) :
    inner ℝ (A (x+y)) (x+y) =
      inner ℝ (A x) x + inner ℝ (A y) y + 2 * inner ℝ (A x) y := by
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,
    real_inner_comm (x := x) (y := A y),← h x y]
  ring

omit [FiniteDimensional ℝ E] in
theorem conjugate (h : A.IsSymmetric) (k : B.IsSymmetric)
    (f : Second F A) (g : Second G B) (e : ∀ᶠ x in 𝓝 0, G (R x) = F x) (x : E) :
    B (R x) = R (A x) := by
  have q := quadratic f g e
  have p (y : E) : inner ℝ (B (R x)) (R y) = inner ℝ (R (A x)) (R y) := by
    have z := q (x+y)
    rw [map_add,expand k,expand h,q x,q y] at z
    rw [R.inner_map_map]
    linarith
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  obtain ⟨y,hy⟩ := R.surjective (B (R x) - R (A x))
  rw [inner_sub_left,← hy,p,sub_self]

theorem transfer (h : A.IsSymmetric) (k : B.IsSymmetric)
    (f : Second F A) (g : Second G B) (e : ∀ᶠ x in 𝓝 0, G (R x) = F x) (x : E) :
    root k (R x) = R (root h x) := equivariant h k _ R (conjugate h k f g e) x

end
end YMCS.HighForm
