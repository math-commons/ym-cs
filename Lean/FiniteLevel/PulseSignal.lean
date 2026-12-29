import PulseScalar
/-!
# Normalized signed characteristic functions contract at every frequency
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}

def signal (β : ℝ) (k : ℕ) (r : ℝ) := Fourier e x β k (r * √β) / Z N β k

lemma Fourier_le (d : EvenBox N) (β : ℝ) (k : ℕ) (r : ℝ) :
    ‖Fourier e x β k r‖ ≤ ‖Z N β k‖ := by
  have u : Continuous (fun s : Sample N => density β k s.1 * wave (r * force e x s)) :=
    ((density_continuous β k).comp continuous_fst).mul
      (wave_cont.comp (continuous_const.mul (force_cont e x)))
  have w (a : Line N) : ‖∫ U, density β k U * wave (r * force e x (U,a)) ∂prior N‖ ≤ ‖Z N β k‖ := by
    obtain ⟨F,h⟩ := phase e x a r
    have q := F.contraction d β k
    rw [h] at q
    exact q
  rw [Fourier,integral_prod_symm _ (u.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simpa using norm_integral_le_of_norm_le_const (μ:=upright N) (Eventually.of_forall w)

lemma contraction (d : EvenBox N) (β : ℝ) (k : ℕ) (r : ℝ) :
    ‖signal e x β k r‖ ≤ 1 := by
  rw [signal,norm_div]
  exact div_le_one_of_le₀ (Fourier_le e x d β k _) (norm_nonneg _)

lemma unweight (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (r : ℝ) :
    ‖Fourier e x β k (r*√β) - shifted e β k x (tune β r) * profile β r‖ ≤
      (4 * Real.exp c * r^2 / β) * ‖Z N β k‖ := by
  have y : 0 < β := by linarith
  have h := undo e x d p b w (tune β r)
  rw [frequency y] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have q := mul_le_mul_of_nonneg_right (cost_le y r) (show 0 ≤ 2/β by positivity)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left q (Real.exp_pos c).le) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring)

#print axioms Fourier_le
#print axioms contraction
#print axioms unweight

end Pulse
end YMCS.Torus.WilsonLoop.Time
