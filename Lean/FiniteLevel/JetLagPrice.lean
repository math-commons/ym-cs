import JetLawCosts
/-!
# An extra inverse blocking factor for older deviations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}

def factor (l : ℕ+) (n : ℕ) := ((l.val:ℝ)^n)⁻¹

lemma factor_pos (l : ℕ+) (n : ℕ) : 0 < factor l n := by unfold factor; positivity

namespace Layer
variable (w : Layer r X z ρ)

lemma decrease (n : ℕ) (D : ℝ) :
    factor l n * (D * (z*w.β)^3) / (l.val:ℝ)^4 =
      factor l (n+1) * (D * (z*w.F)^3) := by
  unfold factor F
  rw [pow_succ _ n]
  field_simp

lemma leaf_decrease (n : ℕ) :
    factor l n * r.oddLeaf z w.β / (l.val:ℝ)^4 = factor l (n+1) * r.oddLeaf z w.F :=
  w.decrease n r.oddD

lemma bond_decrease (n : ℕ) :
    factor l n * r.oddBond z w.β / (l.val:ℝ)^4 ≤ factor l (n+1) * r.oddBond z w.F := by
  have e := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left w.mono w.hz.le) r.decay.le))
  rw [Rule.oddBond,Rule.oddBond,← mul_assoc,mul_div_right_comm,w.decrease,← mul_assoc _ _ (exp (-(r.c*(z*w.F))))]
  have b := r.oddH_pos
  have c := w.hz
  have d := w.fp
  have f := factor_pos l (n+1)
  refine mul_le_mul_of_nonneg_left e ?_
  positivity

#print axioms leaf_decrease
#print axioms bond_decrease
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
