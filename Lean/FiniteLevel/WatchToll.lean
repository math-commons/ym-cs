import WatchCharge
/-!
# Charged products of spatial layer readings and normalized face budgets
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {β A B c D : ℝ} {k : ℤ} {f g u v : Field N → ℂ}
open Vacuum.Forest

variable {i : Axis} (H : List (Layer N i)) (S : Finset (Place N))

def combine (β : ℝ) (k : ℤ) (f : Field N → ℂ) :=
  Pulse.read β k S (fun U => Layer.eval H U * f U)

lemma combine_sub (β : ℝ) (k : ℤ) (a : Continuous f) (y : Continuous g) :
    combine H S β k f - combine H S β k g = combine H S β k (fun U => f U - g U) := by
  unfold combine
  simp only [mul_sub]
  exact read_sub _ _ _ ((Layer.continuous H).mul a) ((Layer.continuous H).mul y)

lemma combine_bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (u : Budget f A) :
    ‖combine H S β k f‖ ≤ A * (Real.exp (c*S.card) * ‖Z N β k‖) := by
  have v : Mirror.Charge β (c + -c) (fun x => Real.exp (β/2*x)) :=
    ⟨by fun_prop,fun x => (Real.exp_pos _).le,fun x _ => by simp⟩
  obtain ⟨F,h⟩ := u.ok
  have q := F.layer_charge H d p b w v S
  rw [h,neg_mul,neg_neg] at q
  have e : combine H S β k f = (A:ℂ)*combine H S β k (fun U => f U / (A:ℂ)) := by
    unfold combine Pulse.read Pulse.sample
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun U => ?_
    have := Complex.ofReal_ne_zero.mpr u.pos.ne'
    dsimp only
    field_simp
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u.pos]
  exact mul_le_mul_of_nonneg_left q u.pos.le

#print axioms combine_sub
#print axioms combine_bound

end Watch
end YMCS.Torus.WilsonLoop.Time
