import LoopTimeChargeProbeGain
/-!
# Uniform charge suppression with bounded positive-type spectators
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

variable {x : Base N} (f : Probe x m)

lemma Probe.unnorm (d : EvenBox N) (p : 0 ≤ β) (k : ℕ) {t : ℝ} (v : 0 ≤ t) :
    ‖inserted e β k f.fn‖ ≤
      Real.exp ((4*fee β t - (m-2*(k:ℝ))*t) * (n+1)) * ‖Z N β k‖ := by
  have q := (f.gain e (no_self d) p k v).trans
    ((Complex.re_le_norm _).trans (f.upper e d p k t))
  have r := inserted_pos e (no_self d) p k f.type
  have w (u : ℂ) (p : 0 ≤ u) : ‖u‖ = u.re := by
    have i := Complex.nonneg_iff.mp p
    have y : (u.re:ℂ) = u := Complex.ext rfl i.2
    exact (congrArg norm y.symm).trans (Complex.norm_of_nonneg i.1)
  rw [w _ r]
  have e' : (4*fee β t - (m-2*(k:ℝ))*t) * (n+1) =
      4*(n+1)*fee β t - (m-2*(k:ℝ))*(n+1)*t := by ring
  rw [e',Real.exp_sub,div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact q

theorem Probe.decay (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) {t : ℝ} (v : 0 ≤ t) :
    0 ≤ measured e β k f.fn ∧
    ‖measured e β k f.fn‖ ≤
      Real.exp ((4*fee β t - (m-2*(k:ℝ))*t) * (n+1)) := by
  refine ⟨measured_pos e d p k f.type,?_⟩
  rw [measured,norm_div,div_le_iff₀ (norm_pos_iff.mpr (real_norm d p k).ne')]
  exact f.unnorm e d (zero_le_one.trans p) k v

theorem Probe.exponential (d : EvenBox N) (p : 1 ≤ β) (k : ℕ)
    (l : 2*k ≤ m) (s : (m:ℝ)-2*k ≤ 8*β) :
    0 ≤ measured e β k f.fn ∧
    ‖measured e β k f.fn‖ ≤
      Real.exp (-((m:ℝ)-2*k)^2/16 * ((n+1)/β)) := by
  have q : 0 < β := lt_of_lt_of_le zero_lt_one p
  have v : (0:ℝ) ≤ (m:ℝ)-2*k := sub_nonneg.mpr (by exact_mod_cast l)
  have z := f.decay e d p k (div_nonneg v (by positivity : 0 ≤ 8*β))
  refine ⟨z.1,z.2.trans (Real.exp_le_exp.mpr ?_)⟩
  exact (mul_le_mul_of_nonneg_right (fee_select v s q) (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq
    (by ring)


end Charge

#print axioms Charge.Probe.unnorm
#print axioms Charge.Probe.decay
#print axioms Charge.Probe.exponential

end YMCS.Torus.WilsonLoop.Time
