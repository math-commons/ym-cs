import LoopTimeChargeLocalPair
/-!
# Positive type gives a lower bound on the normalized local pair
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

lemma measured_sub (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) {f : Line N → ℂ}
    (u : Continuous f) (a : ℂ) :
    measured e β k (fun g => f g - a) = measured e β k f - a := by
  have q : (∫ b : Sample N, density β k b.1 ∂lawSample N) = Z N β k := by
    rw [lawSample,integral_fun_fst]
    simp [Z]
  rw [measured,measured,inserted,inserted]
  simp only [sub_mul]
  have c : Continuous (fun b : Sample N => density β k b.1) :=
    (density_continuous β k).comp continuous_fst
  have y : Continuous (fun b => f (loop e b) * density β k b.1) :=
    (u.comp (loop_cont e)).mul c
  rw [integral_sub (y.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((c.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul a),
    integral_const_mul,q,sub_div,mul_div_cancel_right₀ _ (real_norm d p k).ne']

lemma local_lower (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ) (x : Base N) (h : SU) :
    constantPiece (monomial m) (2^m) h ≤ measured e β k (localPair x m h) := by
  have a := measured_pos e d p k (subtraction x m h)
  rw [measured_sub e d p k (f:=localPair x m h)
    ((localPair_cont x m).comp (continuous_const.prodMk continuous_id))] at a
  exact sub_nonneg.mp a

end Charge

#print axioms Charge.measured_sub
#print axioms Charge.local_lower

end YMCS.Torus.WilsonLoop.Time
