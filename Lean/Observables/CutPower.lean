import CutNormalize

/-!
# The thermal purity of an operator reconstructed from its positive cuts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
open Strip.Cutoff
variable {ι I : Type} [Fintype ι] [Fintype I]
  {p : ι → ℝ} {P F D : ι → Matrix I I ℂ}
  {A B C : Matrix I I ℂ} {c v ε : ℝ} {r : ℕ}

variable [DecidableEq I]

def operatorPurity (A : Matrix I I ℂ) := (A*A).trace.re / (A.trace.re)^2

omit [DecidableEq I] in
lemma square_normalized (A : Matrix I I ℂ) :
    (normalize A * normalize A).trace.re = operatorPurity A := by
  rw [normalize,operatorPurity,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.real_smul,Complex.re_ofReal_mul]
  ring

theorem PositiveCuts.impurity (s : PositiveCuts F) :
    1 - operatorPurity (∑ x, F x) =
      softness (probability F) (posterior F) + fluct (probability F) (posterior F) := by
  rw [← purity_split s.law s.unit,s.mean,square_normalized]

def CutTest (A : Matrix I I ℂ) (c : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (F : FieldM ι I) (v : ℝ),
    PositiveCuts F ∧ (∑ x, F x) = A ∧ Estimate (probability F) (posterior F) v ∧
    softness (probability F) (posterior F) + v ≤ c

theorem CutTest.lower (a : CutTest A c) : 1-c ≤ operatorPurity A := by
  obtain ⟨_,_,F,v,s,rfl,u,j⟩ := a
  have w := u.bound s.law (fun x => (s.states x).1)
  linarith only [j,w,s.impurity]

lemma operator_price (A : Matrix I I ℂ) (m : ℕ) (x : ℝ) :
    operatorPurity (A^m) =
      exp (-((m+m:ℕ):ℝ)*x) * (A^(m+m)).trace.re /
        (exp (-(m:ℝ)*x) * (A^m).trace.re)^2 := by
  rw [operatorPurity,pow_add,Nat.cast_add,neg_add,add_mul,exp_add,mul_pow,
    ← sq (exp (-(m:ℝ)*x)), mul_div_mul_left _ _ (by positivity : exp (-(m:ℝ) * x)^2 ≠ 0)]

lemma cut_price (H : Strip.Cutoff.Panel) {δ : ℝ} (j : 0 < δ) {m : ℕ} (g : 0 < m) (x : ℝ) :
    operatorPurity (H.T^m) = Strip.Cutoff.traceAt (weights H x δ) (δ*m + δ*m) /
      Strip.Cutoff.traceAt (weights H x δ) (δ*m)^2 := by
  rw [operator_price H.T m x,← mul_add,← Nat.cast_add,Strip.Cutoff.traceAt,Strip.Cutoff.traceAt,
    (power_sum j H x (show 0 < m+m by omega)).tsum_eq,(power_sum j H x g).tsum_eq]

#print axioms square_normalized
#print axioms PositiveCuts.impurity
#print axioms CutTest.lower
#print axioms operator_price
#print axioms cut_price

end YMCS.Five.Exterior.Slab.Integrated
