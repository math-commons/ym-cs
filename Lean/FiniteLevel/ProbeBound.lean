import ProbeMean
/-!
# A single spatial source probes both physical time lengths without a probability factor
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane CapSignal SiteCut.MomentCap
variable (n m j : ℕ)

variable (l : ℕ)

def shortProbe (f : Links (spatial n m j) → ℂ) :=
  probe (first_count n m j) l (coefficient m j) (radius m j) f

def longProbe (f : Links (spatial n m j) → ℂ) :=
  probe (second_count n m j) l (coefficient m j) (radius m j) f

def absoluteProbe (f : Links (spatial n m j) → ℂ) :=
  (shortProbe n m j l (fun x => (‖f x‖ : ℂ))).re

variable {f : Links (spatial n m j) → ℂ}

theorem shortProbe_eq (cf : Continuous f) :
    absoluteProbe n m j l f =
      ∫ x, ‖f x‖ * shortWall n m j l x ∂sides (spatial n m j) := by
  rw [absoluteProbe,shortProbe,probe_real _ _ _ _ (f:=fun x => ‖f x‖) cf.norm,
    Complex.ofReal_re]
  rfl

theorem longProbe_le (cf : Continuous f) :
    ‖longProbe n m j l f‖ ≤
      ∫ x, ‖f x‖ * longWall n m j l x ∂sides (spatial n m j) :=
  probe_norm (second_count n m j) l _ _ cf

theorem weighted_bound (cf : Continuous f) {a : ℝ}
    (v : ∀ x, longWall n m j l x ≤ a * shortWall n m j l x) :
    ‖longProbe n m j l f‖ ≤ a * absoluteProbe n m j l f := by
  apply (longProbe_le n m j l cf).trans
  rw [shortProbe_eq n m j l cf,← integral_const_mul]
  have c : Continuous (shortWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (first_count n m j) l _ _)
  have d : Continuous (longWall n m j l) :=
    Complex.continuous_re.comp (fixed_cont (second_count n m j) l _ _)
  apply integral_mono ((cf.norm.mul d).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul (cf.norm.mul c)).integrable_of_hasCompactSupport (.of_compactSpace _))
  intro x
  simp only [Pi.mul_apply]
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (v x) (norm_nonneg _)

theorem probe_comparison (cf : Continuous f) :
    ‖longProbe n m j l f‖ ≤ Real.sqrt (CapSignal.part (regularGrid m) l n 2 j) *
      absoluteProbe n m j l f := by
  apply weighted_bound n m j l cf
  intro x
  have p := (pinned_nonnegative n m j x l).1
  have q := (signed_nonnegative n m j l).2
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) p)
  rw [mul_pow,sq_sqrt q,mul_comm]
  exact comparison n m j x l

theorem test_win (cf : Continuous f) {b : ℝ}
    (q : b * CapSignal.part (regularGrid m) l n 1 j * absoluteProbe n m j l f <
        ‖longProbe n m j l f‖) : wins l n m j b := by
  by_contra! v
  unfold wins at v
  push Not at v
  exact q.not_ge (weighted_bound n m j l cf v)

#print axioms shortProbe_eq
#print axioms longProbe_le
#print axioms weighted_bound
#print axioms probe_comparison
#print axioms test_win

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
