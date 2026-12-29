import TorusStressMoments
/-! Separate a proposed wrong entry by one sufficiently high power after subtracting earlier entries. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {A Z : ι → ℕ → ℝ} {F : ℕ → ℝ} {n : ℕ}

theorem Moves.entry (w : Moves l A Z X F) (j : ℕ) :
    Tendsto (fun i => A i j) l (𝓝 (X j)) := by
  induction j using Nat.strong_induction_on with
  | h j e =>
    apply tendsto_order.mpr
    constructor
    · intro x p
      by_cases r : x < 0
      · exact w.data.mono fun i a => r.trans_le (a.1 j)
      obtain ⟨n,g⟩ := power_separate (le_of_not_gt r) p (F 1)
      have c := (w.sums 1 one_pos).const_mul (x^n)
      have d := w.residual j n e
      filter_upwards [c.eventually_lt d (g.trans_le (omit_lower w.target j n)),w.data]
        with i v b
      by_contra! z
      have y := (b.1 j).trans (padded_ceiling b j)
      exact v.not_ge ((omit_upper b j n).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (b.1 j) z _) y))
    intro y p
    obtain ⟨n,g⟩ := power_separate (w.target.1 j) p (F 1)
    have d := w.residual j n e
    filter_upwards [d.eventually (gt_mem_nhds ((omit_upper w.target j n).trans_lt g)),w.data]
      with i v b
    by_contra! z
    exact v.not_ge ((pow_le_pow_left₀ ((w.target.1 j).trans p.le) z _).trans
      (omit_lower b j n))

end YMCS.Marked.Stress
end
