import LoopStepSpinCenter
/-!
# A derivative lower bound for the fractional triplet contribution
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

namespace Step
open Reference Vacuum.Forest

namespace Wind

lemma fraction {ε y h y' h' a b r : ℝ} (p : 0 < y)
    (q : 0 ≤ h) (c : h ≤ y) (e : 0 ≤ ε) (s : 0 ≤ b)
    (Y : y' ≤ a*y+b*h+ε*y) (H : a*h+b*r-ε*y ≤ h')
    (R : h^2 ≤ r*y) :
    -(2*ε) ≤ (h'*y-h*y')/y^2 := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left R s, mul_le_mul_of_nonneg_right H p.le,
    mul_le_mul_of_nonneg_left Y q, mul_le_mul_of_nonneg_left c (mul_nonneg e p.le)]

variable {H Y : ℝ → ℝ} {ε : ℝ}

structure Response (H Y : ℝ → ℝ) (ε : ℝ) : Prop where
  nonnegative : 0 ≤ ε
  weights : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < Y t ∧ 0 ≤ H t ∧ H t ≤ Y t
  drift : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ (a b r y h : ℝ),
    HasDerivAt Y y t ∧ HasDerivAt H h t ∧ 0 ≤ b ∧ H t ^2 ≤ r*Y t ∧
      y ≤ a*Y t+b*H t+ε*Y t ∧ a*H t+b*r-ε*Y t ≤ h

lemma Response.point (p : Response H Y ε) {t : ℝ} (q : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ d : ℝ, HasDerivAt (fun s => H s / Y s + (2*ε)*s) d t ∧ 0 ≤ d := by
  obtain ⟨a,b,r,y,h,z,w,c,l,v,u⟩ := p.drift t q
  obtain ⟨i,j,k⟩ := p.weights t q
  have f := (w.div z i.ne').add ((hasDerivAt_id' t).const_mul (2*ε))
  exact ⟨_,f,by linarith only [fraction i j k p.nonnegative c v u l]⟩

end Wind
end Step

#print axioms Step.Wind.fraction
#print axioms Step.Wind.Response.point

end YMCS.Torus.WilsonLoop.Time
