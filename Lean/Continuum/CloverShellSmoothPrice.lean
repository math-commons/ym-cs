import CloverShellSmoothStackHigh
/-! A single signed sewn expectation controls all polynomial approximants beyond a finite order. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {T A : Mat I}
open Torus.Bridge

theorem charged_of_read (p : 0 ≤ β) (l a b : ℕ) (t : 0 < i) (z : block r 2 f)
    (c : readout β l (dim (span r i) a b) (expand r 2 i f) *
      Real.exp (penalty β l (2*i) (span r i) a b) < Real.exp (n*B-u/32)^(2*i)) :
    Charged β l a b i B r f n u := by
  have g := (entry_limit p (l:ℤ) (dim (span r i) a b) (expand r 2 i f)).mul
    (Real.continuous_exp.continuousAt.tendsto.comp (penalty_limit p (l:ℤ) (2*i) (span r i) a b))
  rw [Int.natAbs_natCast] at g
  unfold Charged
  filter_upwards [g.eventually (gt_mem_nhds c)] with j w H V q
  haveI : Nonempty H.J := heat_nonempty H (by
    have a₀ := q.2.1 1 one_pos
    rw [pow_one] at a₀
    rw [a₀,Complex.ofReal_re]
    exact signed_pos p _ _ _)
  change entry β l j (dim (span r i) a b) (expand r 2 i f) *
      Real.exp (resizeLog (Chart.signedSum β l j) (2*i) (span r i) a b) < _ at w
  rw [entry,span,scale_eq _ (signed_pos p l j) (by omega)] at w
  refine (div_le_iff₀ (pow_pos (normalizer_pos _ _) _)).mp ?_
  apply scale_norm _ t (signed_pos p _ _ _) (Real.exp_pos _).le
  rw [(q.2.2 r f z).2 i t]
  exact (div_le_div_of_nonneg_right (Complex.re_le_norm _)
    (pow_pos (signed_pos p _ _ _) _).le).trans w.le
end Unpaired

end YMCS.Marked.Shell
end
