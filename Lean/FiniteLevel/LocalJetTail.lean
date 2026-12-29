import LocalJetSplit
/-!
# A reduction of the local high-order remainder to polynomially priced homogeneous estimates
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence MeasureTheory
open YMCS.Marked.Rows
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (s : Spare P)
variable [LinearOrder ι] [Fintype ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [Countable α] (μ : Measure E) [μ.IsAddHaarMeasure]
variable (dim : Module.finrank ℝ E = 3) (row : Row V (twice P s))
  {B : Finset ι} {x : ι} (hx : x ∈ B)

def inflated (B : Finset ι) (x : ι) := coeff (boost V) (half P s) μ B x

omit [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem tail_eq (B : Finset ι) (x : ι) (D : ℕ) :
    (∑' m, if D ≤ highOrder V m then ‖jet V P s μ B x m‖ else 0) =
    ∑' m, keep (highOrder V) (inflated V P s μ B x) D m := by
  apply tsum_congr
  intro m
  simp only [keep,jet,inflated,norm_mul,norm_pow,norm_inv,Complex.norm_ofNat,mul_comm]

include dim row hx in
theorem local_tail {A : ℝ} (a : 0 ≤ A) (D K : ℕ)
    (g : ∀ n, D ≤ n → layer (highOrder V) (inflated V P s μ B x) n ≤
      (A * P.t * (n:ℝ)^K)^n) :
    (∑' m, if D ≤ highOrder V m then ‖jet V P s μ B x m‖ else 0) ≤
      reserve A K D * P.t^D := by
  rw [tail_eq]
  have w := weighted V P s μ dim row hx
  simp only [jet_norm] at w
  exact cap _ _ a P.tp.le w.1 w.2 g

#print axioms tail_eq
#print axioms local_tail

end YMCS.Curvature.Jet
