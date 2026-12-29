import DoubleSeparation
import HeatIntegral
import MeasuredScalar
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

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

open YMCS.HighForm

open YMCS.Conditioning

/-- Apply the positive conditioning estimate to actual triples on the
double. f is the difference of log normalizers and g the discrepancy
per radial term. The analytic one-site inequalities are inputs. -/
theorem Double.comparison (a : Double M N) (h : Tall m M) (l : ℕ+)
    {b E L : ℝ} (r : 0 ≤ C) (f f' : ℝ → ℝ) (g : ℝ → Slice.Free l N → ℝ)
    (cont : ContinuousOn f (Set.Icc 0 1)) (z : f 0 = 0)
    (der : ∀ u ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (f' u) u)
    (slope : ∀ u ∈ Set.Ioo (0:ℝ) 1, 2*f' u = ∑ i, g u i)
    (roots : ∀ u ∈ Set.Ioo (0:ℝ) 1, ∀ i,
      Nonempty (YMCS.Conditioning.Root (a.geometry l h) i b C E L (g u i))) :
    |f 1| ≤ Comparison.multiplicity l * Forest.count M *
        ((4*C*L+E)*exp (-(b*m/4))) := by
  obtain ⟨p,_⟩ := a.modes l
  refine normalizer (a.geometry l h) r f f' g (by norm_num : (0:ℝ) < 2) ?_
    cont z der slope roots
  rw [Fintype.card_congr p,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,
    Comparison.count,Nat.cast_ofNat,mul_comm]
  rfl

end Repeated

end
end YMCS.Torus.Vacuum.Forest
