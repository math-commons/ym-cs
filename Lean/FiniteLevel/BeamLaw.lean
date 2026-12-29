import BeamClosed
import BeamReverse
/-!
# A positive spectral measure for either charged profile with explicit wraparound error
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


open scoped ENNReal NNReal BoundedContinuousFunction
variable {n : ℕ} {a : ℝ}

lemma Approximated.fits {p : Bool} {C : Aux.T n → ℂ} (m : Approximated p C)
    {z : ℂ} (r : 0 < z) (b : 0 < a) :
    ∃ μ, Fits a (fun t => (C t / z).re) μ := by
  obtain ⟨W,h,y⟩ := m
  choose D e using fun i => (h i).table
  let c := z.re⁻¹
  have d := Complex.pos_iff.mp r
  have l : 0 ≤ c := inv_nonneg.mpr d.1.le
  refine closure (l:=(atTop : Filter ℕ)) b (fun i => (D i).fits b l) ?_
  intro t
  have f : z = (z.re:ℂ) := Complex.ext rfl d.2.symm
  have u : Tendsto (fun i => (W i t / z).re) atTop (𝓝 (C t / z).re) :=
    (Complex.continuous_re.tendsto _).comp ((y t).div_const z)
  refine u.congr fun i => ?_
  rw [e i t]
  conv_lhs => rw [f]
  rw [Complex.div_ofReal_re,Complex.ofReal_re,div_eq_inv_mul]


open Plane
open Vacuum.Forest.Coupling
variable {j k : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)
variable {ρ : Line N → Mat J} {M : Links N → Mat J}
    {B : Fin (n+1) → Links N → Mat J}
    {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → Links N → ℂ}

variable [DecidableEq J] {V : Mat J} 
    (p : Bool) {F : Field N → ℂ}

variable (x : Base N)

theorem both (d : EvenBox N) (u : 1 ≤ β) (k : ℕ) (b : 0 < a) :
    (∃ μ, Fits a (fun t => (profile e p x β k t).re) μ) ∧
    ∃ μ, Fits a (fun t => (reverseProfile e p x β k t).re) μ :=
  ⟨(modeled e p x (zero_le_one.trans u) k).fits (real_norm d u (k+1)) b,
    (reverseModel e p x (zero_le_one.trans u) k).fits (real_norm d u (k+1)) b⟩

#print axioms Approximated.fits
#print axioms both

end Beam
end YMCS.Torus.WilsonLoop.Time
