import SchurTrace
/-!
# The projected pair trace starts at the exact axial integral
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}
variable {τ : ℝ} {C : Schur.Cov (cube L)}
namespace Frame
variable (s : Frame τ (cube L) β C)
attribute [local instance] measure isBorel


def pairInput (L : ℕ+) (β : ℝ) (n : ℕ) (A : Config L) : ℂ :=
  ((n:ℝ)^6 * observable L n (Real.sqrt β • A) : ℝ)

variable (u : Frame τ (cube L) β (Schur.wilson (cube L))) (ht : 0 < τ)
include ht

theorem input_exact (n : ℕ) : u.avg (pairInput L β n) = (reading L n:ℂ) := by
  let J : u.space →L[ℝ] Config L := Real.sqrt β • u.map
  have p := (Schur.history (u.orbit.history ht)).1
  have h : MaxwellTests ((stdGaussian u.space).map J) :=
    Readout.tests (B:=J) (normalize p u.exactness.readout)
  letI : IsGaussian ((stdGaussian u.space).map J) :=
    (IsGaussian.hasGaussianLaw_id.map J).isGaussian_map
  have g := h.mixed n
  rw [integral_map J.continuous.aemeasurable (continuous_pair L n).aestronglyMeasurable] at g
  change (∫ z, (( (n:ℝ)^6 * observable L n (J z) : ℝ):ℂ) ∂stdGaussian u.space) = _
  rw [integral_complex_ofReal,integral_const_mul,g,Fourier.reading]

theorem input_bound {n : ℕ} {z : ℂ} {b : ℝ}
    (q : Trace τ u (pairInput L β n) z b) :
    ‖z - (reading L n:ℂ)‖ ≤ b := by
  rw [norm_sub_rev,← input_exact u ht]
  exact q.bound

theorem input_lower {m n : ℕ} {z : ℂ} {b : ℝ}
    (q : Trace τ u (pairInput L β n) z b)
    (e : L.val = 8*m*n) (a : 0 < m) (g : 2 ≤ n) : threshold - b ≤ z.re := by
  have j := input_bound u ht q
  rw [norm_sub_rev] at j
  have t := (Complex.re_le_norm _).trans j
  rw [Complex.sub_re,Complex.ofReal_re] at t
  linarith only [t,reading_lower e a g]

end Frame

#print axioms Frame.input_exact
#print axioms Frame.input_bound
#print axioms Frame.input_lower

end YMCS.Curvature.Block
