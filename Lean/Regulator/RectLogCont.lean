import RectTail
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
variable {X : Type} [TopologicalSpace X]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma logdet_cont {A : X → Matrix ι ι ℂ} (p : Continuous A)
    (q : ∀ x, ‖A x‖ ≤ ratio) :
    Continuous (fun x => logdet (A x)) := by
  have g := summable_geometric_of_lt_one ratio_pos.le ratio_lt
  have f (n : ℕ) : Continuous (fun x => summand (A x) n) := by
    exact (p.pow (n+1)).matrix_trace.const_smul (TraceSeries.coeff n)
  exact (continuous_tsum f (g.mul_left (Fintype.card ι:ℝ)) (fun n x =>
    small_term (q x) ratio_lt n)).neg

lemma mixed_cont {U : X → Field M} (p : Continuous U)
    (q : ∀ x, Close width (U x)) :
    Continuous (fun x => logdet (mixed (U x))) :=
  logdet_cont (continuous_const.sub (continuous_const.mul
    ((dirac_continuous.comp p).const_smul (1/5:ℝ)))) (fun x => mixed_small (q x))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
