import LoopTimeChargeExponential
/-!
# Positive type with a tracked number of coefficients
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

variable {G : Type} [Group G] [TopologicalSpace G] {d s : ℕ} {f g : G → ℂ}

/-- A positive-type certificate with an explicit feature count. -/
def Rated (f : G → ℂ) (d : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (u : R → G → ℂ), Fintype.card R = d ∧
  (∀ i, Continuous (u i)) ∧ ∀ a b, f (b * a⁻¹) = ∑ i, conj (u i a) * u i b

lemma Rated.positive (p : Rated f d) : PositiveType f := by
  obtain ⟨R,r,u,_,h,y⟩ := p
  exact ⟨R,r,u,h,y⟩

lemma Rated.unit : Rated (fun _ : G => 1) 1 :=
  ⟨Unit,inferInstance,fun _ _ => 1,by simp,fun _ => continuous_const,by simp⟩

lemma Rated.mul (p : Rated f d) (q : Rated g s) : Rated (fun x => f x * g x) (d*s) := by
  obtain ⟨R,r,u,w,h,y⟩ := p
  obtain ⟨S,l,v,z,t,a⟩ := q
  refine ⟨R × S,inferInstance,fun i b => u i.1 b * v i.2 b,
    by rw [Fintype.card_prod,w,z],fun i => (h _).mul (t _),?_⟩
  intro i j
  dsimp only
  rw [y,a,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [map_mul]
  ring

lemma Rated.pow (p : Rated f d) (m : ℕ) : Rated (fun x => f x ^ m) (d^m) := by
  induction m with
  | zero => simp only [pow_zero];exact .unit
  | succ m ih => simp only [pow_succ]; exact ih.mul p

end Charge

#print axioms Charge.Rated.positive
#print axioms Charge.Rated.unit
#print axioms Charge.Rated.mul
#print axioms Charge.Rated.pow

end YMCS.Torus.WilsonLoop.Time
