import WSignalWaveLaw
/-!
# Uniform two-moment control for every continuum subsequence
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
namespace BandSignal
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
variable {M : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {L : ℕ → ℕ → ℕ} {θ : ℝ} {R : Responses}
    (A : TorusLimit M b k L θ R) (p : ℕ) (m : Index)
    {t c γ : ℝ}

def ceiling (θ c : ℝ) := |envelope θ (1/2)| + |envelope θ (c/2)| + 3

lemma ceiling_pos : 0 < ceiling θ c := by unfold ceiling; positivity

include A in
theorem ceiling_moments (h : 0 < c) (l : c ≤ 1/2) :
    transform R p m 0 ≤ ceiling θ c ∧ transform R p m (c/2-1/2) ≤ ceiling θ c := by
  rw [transform,add_zero,transform,show 1/2+(c/2-1/2)=c/2 by ring]
  have x := envelope_bound A p m (t:=1/2) (by norm_num)
  have y := envelope_bound A p m (t:=c/2) (Set.mem_Ioo.mpr ⟨by positivity, by linarith⟩)
  unfold ceiling
  constructor <;> linarith only [x,y,le_abs_self (envelope θ (1/2)),le_abs_self (envelope θ (c/2)),
    abs_nonneg (envelope θ (1/2)),abs_nonneg (envelope θ (c/2))]

#print axioms ceiling_pos
#print axioms ceiling_moments
end BandSignal
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
