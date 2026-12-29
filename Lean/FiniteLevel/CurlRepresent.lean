import CurlEnergy
/-!
# An explicit representative of the energy dual to each linear curvature observable
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

variable {y : Point L} {r : Grid L}

def dual (F : Probe L) := link L (source F)
def form (A B : Config L) := ∑ d, energy (A d) (B d)

lemma superpose (A : Config L) :
    (∑ d, ∑ y, ∑ b, A d y b • kick y b d) = A := by
  funext c x a
  simp only [Finset.sum_apply,Pi.smul_apply,kick,Pi.zero_apply,pole,smul_eq_mul,ite_apply]
  simp [mul_ite,ite_and]

lemma probe_sum (F : Probe L) (A : Config L) :
    F A = ∑ d, ∑ y, ∑ b, A d y b * F (kick y b d) := by
  conv_lhs => rw [← superpose A]
  simp only [map_sum,map_smul,smul_eq_mul]

lemma dual_image {F : Probe L} (h : onCurls F) (d : Color) (y : Point L) (b : Axis) :
    maxwell (dual F d) y b = F (kick y b d) := by
  have e := (force_mean F y b d).symm.trans (inverse_maxwell h y b d)
  rw [projected] at e
  rw [dual,force_link,real_inner_comm,e]

theorem represent {F : Probe L} (h : onCurls F) (A : Config L) :
    form A (dual F) = F A := by
  rw [probe_sum F A]
  simp only [form,energy_eq,action,dual_image h]

lemma probe_moment (F G : Probe L) :
    ∫ A, F A * G A ∂law L = F (dual G) := by
  rw [integrate (f:=fun A => F A * G A) (F.continuous.mul G.continuous)]
  simp only [projected,dual]
  exact gaussian_inner _ _

theorem energy_covariance {F : Probe L} (h : onCurls F) (G : Probe L) :
    ∫ A, F A * G A ∂law L = form (dual G) (dual F) := by
  rw [represent h,probe_moment]

#print axioms superpose
#print axioms probe_sum
#print axioms dual_image
#print axioms represent
#print axioms probe_moment
#print axioms energy_covariance

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
