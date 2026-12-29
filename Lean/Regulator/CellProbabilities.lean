import CellCanonical
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

variable {m : ℕ}


def excess (e : Site M × Axis) (s : ℝ) :=
  {U : Field M | s < defect (face U e.1 (e.2+1) (e.2+2))}

def probability (F : Field M → ℝ) (e : Site M × Axis) (s : ℝ) :=
  (∫ U in excess e s, F U ∂prior M) / (∫ U, F U ∂prior M)

lemma at_face (e : Site M × Axis) (s : ℝ) (F : Field M → ℝ) :
    (∫ U, F U * (badFace s e).w U ∂prior M) = ∫ U in excess e s, F U ∂prior M := by
  have m : MeasurableSet (excess e s) :=
    measurableSet_lt measurable_const
      (defect_continuous.comp (face_continuous _ _ _)).measurable
  rw [← integral_indicator m]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [badFace,Test.restrict,Test.sure,excess,Set.indicator]
  split <;> simp

lemma chances (t : Faces X X s A) (e : Site M × Axis) :
    probability X.e e s ≤ exp (-A) ∧ probability X.p e s ≤ exp (-A) := by
  have q := t e
  simp only [Test.rare,Test.pure,Test.doubled,at_face] at q
  exact q

lemma factor_price (b : 0 < B) (α A s : ℝ) :
    exp (-(α*s*B - A - 11*log B)) = exp A * B^11 * exp (-(α*s*B)) := by
  rw [show -(α*s*B - A - 11*log B) = A + 11*log B + -(α*s*B) by ring,
    exp_add,exp_add,show (11:ℝ) = ↑(11:ℕ) by norm_num,exp_nat_mul,exp_log b]

end
end YMCS.Torus.Vacuum.Forest
