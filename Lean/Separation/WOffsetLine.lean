import WOffsetFlap
/-! Testing along the transverse direction needs stability only in the normal direction. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

namespace Projection
variable (J : Projection) {D : ∀ i, Plane.Base (M i) → ℂ} {F : UnitAddCircle → ℂ}

lemma line_bound (F : C(UnitAddCircle,ℂ)) (D : Plane.Base N → ℂ)
    (x : Plane.Base N) (A : ℝ) (h : ∀ y, ‖D (J.splice 0 y) - D (J.splice x y)‖ ≤ A) :
    ‖J.line F D 0 - J.line F D x‖ ≤ ‖F‖ * A := by
  simp only [line,probeSum,← sum_sub_distrib,← mul_sub,div_mul_eq_mul_div,← sub_div]
  refine (norm_sum_le _ _).trans (sample_card (N:=N)
    (f:=fun y => F (J.side (chart N y)) * (D (J.splice 0 y) - D (J.splice x y))) ?_)
  intro y
  rw [norm_mul]
  exact mul_le_mul (F.norm_coe_le_norm _) (h y) (norm_nonneg _) (norm_nonneg _)

lemma line_stable (F : C(UnitAddCircle,ℂ)) (x : ∀ i, Plane.Base (M i))
    (a : ∀ y : ∀ i, Plane.Base (M i), Tendsto (fun i =>
      D i (J.splice 0 (y i)) - D i (J.splice (x i) (y i))) atTop (𝓝 0)) :
    Tendsto (fun i => J.line F (D i) 0 - J.line F (D i) (x i)) atTop (𝓝 0) := by
  let U := fun i (y : Plane.Base (M i)) => ‖D i (J.splice 0 y) - D i (J.splice (x i) y)‖
  have b (i : ℕ) : ∃ y, ∀ v, U i v ≤ U i y := by
    obtain ⟨y,_,q⟩ := exists_max_image univ (U i) univ_nonempty
    exact ⟨y,fun v => q v (mem_univ _)⟩
  choose y g using b
  have p := (a y).norm.const_mul ‖F‖
  rw [norm_zero,mul_zero] at p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => J.line_bound F (D i) (x i) _ (g i)) p

theorem line_zero (m : RefinesSpace M) (w : WeakZero M D)
    (s : ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ x : ∀ i, Plane.Base (M (j i)),
      Tendsto (fun i => J.normal (chart _ (x i))) atTop (𝓝 0) →
      ∀ y : ∀ i, Plane.Base (M (j i)), Tendsto (fun i =>
        D (j i) (J.splice 0 (y i)) - D (j i) (J.splice (x i) (y i))) atTop (𝓝 0))
    (F : C(UnitAddCircle,ℂ)) :
    Tendsto (fun i => J.line F (D i) 0) atTop (𝓝 0) := by
  refine identify _ (fun i => J.line F (D i)) (fun k i => weight (J.flap k) (M i))
    (fun k => weights_good m (J.flap_mass k)) (J.weak_line m w F.continuous) ?_
  intro j e x a
  exact J.line_stable (M:=M ∘ j) (D:=fun i => D (j i)) F x (s j e x (J.flap_zero (M:=M ∘ j) x a))

end Projection
#print axioms Projection.line_zero

end YMCS.Torus.WilsonLoop.Time.Separation
