import LoopTimeChargeUpper
/-!
# Exponential decorrelation of charged winding pairs before normalization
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

lemma inserted_norm (d : EvenBox N) (p : 0 ≤ β) (k m : ℕ)
    {x y : Base N} (a : x ≠ y) (h : y.2 = x.2) {t : ℝ} (v : 0 ≤ t) :
    ‖inserted e β k (chargedPair x y m)‖ ≤
      Real.exp ((4*fee β t - (m-2*(k:ℝ))*t) * (n+1)) * ‖Z N β k‖ := by
  have q := (gain e (no_self d) p k m a v).trans
    ((Complex.re_le_norm _).trans (upper e x d p k h m t))
  have r := inserted_pos e (no_self d) p k (pair_pos x y m)
  have w (u : ℂ) (p : 0 ≤ u) : ‖u‖ = u.re := by
    have i := Complex.nonneg_iff.mp p
    have y : (u.re:ℂ) = u := Complex.ext rfl i.2
    exact (congrArg norm y.symm).trans (Complex.norm_of_nonneg i.1)
  rw [w _ r]
  have e' : (4*fee β t - (m-2*(k:ℝ))*t) * (n+1) =
      4*(n+1)*fee β t - (m-2*(k:ℝ))*(n+1)*t := by ring
  rw [e',Real.exp_sub,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact q

end Charge

#print axioms Charge.inserted_norm

end YMCS.Torus.WilsonLoop.Time
