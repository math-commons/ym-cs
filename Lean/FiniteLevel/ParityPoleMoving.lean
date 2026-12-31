import ActualMove
import AxialEven
import AxialEquality
/-!
# A real classical factor at every nearby low field

Vary the classical parameter in each of the three represented factors
before taking the quotient that gives the physical signed source.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {t z : ℝ} {k : ℤ}
    {V : SeriesMat l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}
    {G G₁ G₂ G₃ : JointSource l M}

open Conversion YMCS.AnalyticHistory Angular

def MovingReal (G : JointSource l M) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ),
    ∀ b : ℝ, ∃ y : ℝ, response G b u x = Complex.exp (y:ℂ) * response G 0 u x

lemma real_factor (F : Space2 l M → ℝ) (U : Field (fine l M)) (b z : ℝ)
    (O : Op l M) (x : Slot l M → ℝ) :
    ∃ y : ℝ, physicalFactor F k U b z O x =
      Complex.exp (y:ℂ) * physicalFactor F k U 0 z O x := by
  refine ⟨(b^2)⁻¹ * (-(F (injection O z x) - F 0 - freeTerm z x)),?_⟩
  simp [physicalFactor]

theorem moving_real (f : RepresentsFeed B t z k V S G N) : MovingReal G := by
  filter_upwards [f,Propagation.boxes] with u e hu
  obtain ⟨_,W,_,a⟩ := e hu
  filter_upwards [a,Propagation.boxes] with x d hx b
  obtain ⟨y,h⟩ := real_factor (k:=k) (leftAction B (atField t (enter t u)))
    (B.center (lift (atField t (enter t u)))) b z (HighForm.root W.symm) x
  refine ⟨y,?_⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (oldAt S N (unitPoint u hu)))
  rw [mul_left_comm _ (Complex.exp (y:ℂ)),response_eq hu hx,response_eq hu hx,
    ← Complex.exp_add,← Complex.exp_add,d hx b,d hx 0]
  dsimp only
  rw [h,mul_assoc]

theorem MovingReal.join (a : MovingReal G₁) (b : MovingReal G₂) (c : MovingReal G₃) :
    MovingReal (joined G₁ G₂ G₃) := by
  filter_upwards [a,b,c,Propagation.boxes] with u f g h hu
  filter_upwards [f,g,h,Propagation.boxes] with x p q r hx d
  obtain ⟨i,e⟩ := p d
  obtain ⟨j,y⟩ := q d
  obtain ⟨k,z⟩ := r d
  refine ⟨i+j-k,?_⟩
  rw [response_exp d hu hx,response_exp 0 hu hx,e,y,z,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.exp_sub,Complex.exp_add,mul_mul_mul_comm,mul_div_mul_comm]

#print axioms moving_real
#print axioms MovingReal.join
end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
end
