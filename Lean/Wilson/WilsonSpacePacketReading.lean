import WilsonSpacePacketTensor
/-!
# A uniform bilinear estimate on the full test-function ball
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}

variable {K K' : ℝ × ℝ → ℂ} {f j : ℝ → ℂ}

def reading (K : ℝ × ℝ → ℂ) (f j : ℝ → ℂ) :=
  ∫ x, conj (f x.1) * j x.2 * K x ∂both

theorem reading_eq (hf : MemLp f 2 clock) (hj : MemLp j 2 clock) (h : MemLp K 2 both) :
    reading K f j = ⟪(tens_L2 hf hj).toLp _,h.toLp _⟫_ℂ := by
  rw [reading,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(tens_L2 hf hj).coeFn_toLp,h.coeFn_toLp] with x u d
  rw [u,d,RCLike.inner_apply,tens,map_mul,starRingEnd_self_apply,mul_comm]

theorem reading_error (hf : MemLp f 2 clock) (hj : MemLp j 2 clock)
    (h : MemLp K 2 both) (h' : MemLp K' 2 both) :
    ‖reading K f j - reading K' f j‖ ≤
      ‖hf.toLp _‖ * ‖hj.toLp _‖ * Real.sqrt (∫ x, ‖K x - K' x‖^2 ∂both) := by
  rw [reading_eq hf hj h,reading_eq hf hj h',← inner_sub_right,← tens_bound]
  have e : (h.sub h').toLp _ = h.toLp _ - h'.toLp _ := by
    apply Lp.ext
    filter_upwards [(h.sub h').coeFn_toLp,Lp.coeFn_sub (h.toLp _) (h'.toLp _),
      h.coeFn_toLp,h'.coeFn_toLp] with x a b c d
    rw [a,b,Pi.sub_apply,Pi.sub_apply,c,d]
  have v := L2_square (h.sub h')
  rw [e] at v
  simp only [Pi.sub_apply] at v
  rw [← v,Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

#print axioms reading_eq
#print axioms reading_error
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
