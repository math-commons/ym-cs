import ParityEventChange
import JetOddResponse
/-!
# The cut versus uncut third cumulant, with all seven moments retained
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace YMCS.Conditioned
variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} {f : Ω → ℝ}
open Curvature.Jet.Response

structure ThirdMoments (μ : Measure Ω) (h f g : Ω → ℝ) (A B C : ℝ) : Prop where
  phase : Moment μ h A
  first : Moment μ f B
  second : Moment μ g C
  joint : Moment μ (fun x => f x * g x) (B*C)
  left : Moment μ (fun x => h x * f x) (A*B)
  right : Moment μ (fun x => h x * g x) (A*C)
  top : Moment μ (fun x => h x * (f x * g x)) (A*B*C)

theorem Cutoff.third_error [IsProbabilityMeasure μ] {ε A B C : ℝ} {h g : Ω → ℝ}
    (p : Cutoff μ ν ε) (t : ThirdMoments μ h f g A B C) :
    |third ν h f g - third μ h f g| ≤ 24 * ε * (A*B*C) := by
  have a := p.compare t.phase
  have b := p.compare t.first
  have c := p.compare t.second
  obtain ⟨i,j⟩ := abs_le.mp (p.compare t.top).diff
  obtain ⟨u,v⟩ := abs_le.mp (a.two (p.compare t.joint))
  obtain ⟨w,y⟩ := abs_le.mp (b.two (p.compare t.right))
  obtain ⟨q,r⟩ := abs_le.mp ((p.compare t.left).two c)
  obtain ⟨s,z⟩ := abs_le.mp (a.three b c)
  rw [third,third,abs_le]
  unfold cov
  constructor <;> linarith only [i,j,u,v,w,y,q,r,s,z]

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def radiusLoss (n : ℕ) (r : ℝ) :=
  2 * Real.sqrt (n * tailConstant E) * Real.exp (-(r^2)/8)

theorem radius_pos (n : ℕ) (r : ℝ) : 0 ≤ radiusLoss E n r := by
  unfold radiusLoss
  positivity

theorem product_cut (ι : Type) [Fintype ι] {r : ℝ} (hr : 0 < r)
    (small : radiusLoss E (Fintype.card ι) r ≤ 1) :
    Cutoff (full ι E) (product volume r) (radiusLoss E (Fintype.card ι) r) := by
  refine ⟨radius_pos ..,small,window ι E r,measurable_window,full_restrict hr,?_⟩
  refine (product_tail hr.le).trans_eq ?_
  rw [radiusLoss,mul_assoc,mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ)),mul_pow,
    Real.sq_sqrt (mul_nonneg (by positivity) (tail_nonneg (E:=E))),sq (Real.exp _),← Real.exp_add,
    show -(r^2)/8 + -(r^2)/8 = -(r^2)/4 by ring,mul_assoc]

#print axioms Cutoff.third_error
#print axioms product_cut
end YMCS.Conditioned
end
