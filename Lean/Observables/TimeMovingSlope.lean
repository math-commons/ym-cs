import TimeGroup

/-!
# A moving derivative controls the secants crossing either cut
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}
variable {S : Fin m → Bool} {d : I → ℝ}

lemma moving_slope {f : ℝ → ℝ → ℝ}
    (d : ∀ᶠ b : ℝ × ℝ in 𝓝 (0,T), DifferentiableAt ℝ (f b.1) b.2)
    (e : Tendsto (fun b : ℝ × ℝ => deriv (f b.1) b.2) (𝓝 (0,T)) (𝓝 z)) :
    Tendsto (fun u => (f u (T+u) - f u T)/u) (𝓝[≠] 0) (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨δ,h,q⟩ := Metric.eventually_nhds_iff.mp (d.and (Metric.tendsto_nhds.mp e ε p))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) h),
    self_mem_nhdsWithin] with u y hu
  have a : |u| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using y
  have b := abs_lt.mp a
  have r : ∀ x, -δ < x - T → x - T < δ →
      DifferentiableAt ℝ (f u) x ∧ dist (deriv (f u) x) z < ε := by
    intro x i j
    apply q (y:=(u,x))
    simpa only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,abs_lt] using
      And.intro b (And.intro i j)
  rcases lt_or_gt_of_ne (show u ≠ 0 from hu) with hn | hp
  · have m := fun x (hx : x ∈ Set.Icc (T+u) T) => r x (by linarith [hx.1]) (by linarith [hx.2])
    obtain ⟨x,hx,w⟩ := exists_deriv_eq_slope (f u) (show T+u < T by linarith)
      (fun x hx => (m x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (m x (Set.Ioo_subset_Icc_self hx)).1.differentiableWithinAt)
    rw [show (f u (T+u) - f u T)/u = (f u T - f u (T+u))/(T-(T+u)) by
      rw [show T-(T+u) = -u by ring, ← neg_sub (f u (T+u)), neg_div_neg_eq], ← w]
    exact (m x (Set.Ioo_subset_Icc_self hx)).2
  have m := fun x (hx : x ∈ Set.Icc T (T+u)) => r x (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨x,hx,w⟩ := exists_deriv_eq_slope (f u) (show T < T+u by linarith)
    (fun x hx => (m x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (m x (Set.Ioo_subset_Icc_self hx)).1.differentiableWithinAt)
  rw [add_sub_cancel_left] at w
  rw [← w]
  exact (m x (Set.Ioo_subset_Icc_self hx)).2

#print axioms moving_slope

end YMCS.Marked.InfiniteBox.Cylinder.Motion
