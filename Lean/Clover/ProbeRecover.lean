import ProbePush
/-!
# Recover the unsmoothed density from two-sided averages with a finite error
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData

namespace Probe
variable {X : Type*} [Group X] {H : X → Prop} {A B : Set (X → ℝ)}
  {b d : ℝ} {i j n : ℕ}

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ}

def Tests (μ : Measure X) (f : X → ℂ) (K : ℝ) :=
  ∀ x y : X, Integrable (fun g => f (x*g*y)) μ ∧
    ‖∫ g, f (x*g*y) ∂μ‖ ≤ K * μ.real Set.univ

omit [IsFiniteMeasure μ] in
theorem Tests.sub (e : Tests μ f K) (z : X) :
    Tests μ (jump z f) (2*K) := by
  intro x y
  obtain ⟨a,u⟩ := e x y
  obtain ⟨b,v⟩ := e x (y*z)
  simp only [jump, mul_assoc (x*_) y z]
  refine ⟨a.sub b,?_⟩
  rw [integral_sub a b]
  exact (norm_sub_le _ _).trans (by linarith only [u,v])

theorem Tests.peel (e : Tests μ f K) (p₀ : 0 < μ.real Set.univ) (x : X)
    (u : ∀ᵐ g ∂μ, ‖jump g f x‖ ≤ b) :
    ‖f x‖ ≤ K + b := by
  have e₀ : Integrable (fun g => f (x*g)) μ ∧ ‖∫ g, f (x*g) ∂μ‖ ≤ K * μ.real Set.univ := by
    simpa only [mul_one] using e x 1
  have t := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun g => f x - f (x*g)) u
  rw [integral_sub (integrable_const _) e₀.1, integral_const] at t
  have v := norm_le_norm_sub_add (μ.real Set.univ • f x) (∫ g, f (x*g) ∂μ)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos p₀] at v
  exact le_of_mul_le_mul_left (by linarith only [v, e₀.2,t] : μ.real Set.univ * ‖f x‖ ≤
    μ.real Set.univ * (K+b)) p₀

omit [MeasurableSpace X] in
lemma snoc (g : X) (L : List X) (f : X → ℂ) :
    delta L (jump g f) = delta (L ++ [g]) f := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [delta, ih, List.cons_append]

theorem Tests.recover (e : Tests μ f K) (p₀ : 0 < μ.real Set.univ)
    (hu : ∀ᵐ g ∂μ, H g) (n : ℕ)
    (u : ∀ L : List X, L.length = n → (∀ g ∈ L, H g) → ∀ x, ‖delta L f x‖ ≤ b) (x : X) :
    ‖f x‖ ≤ (2^n - 1)*K + b := by
  induction n generalizing f K with
  | zero => simpa only [delta,pow_zero,sub_self,zero_mul,zero_add] using u [] rfl (by simp) x
  | succ n ih =>
    rw [show (2^(n+1)-1)*K + b = K + ((2^n-1)*(2*K) + b) by ring]
    apply e.peel p₀
    filter_upwards [hu] with g hg
    apply ih (e.sub g)
    intro L hL hH y
    rw [snoc]
    apply u _ (by simp [hL])
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    exact ha.elim (hH _) (fun h => h.symm ▸ hg)

#print axioms Tests.recover

end Probe

end YMCS.Level.PureGuard
