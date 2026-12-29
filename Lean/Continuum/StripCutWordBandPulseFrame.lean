import StripCutWordBandPulse
/-! The normalized commutator square and a bounded test of it, both inside the same transfer frame. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

lemma Frame.pulse_at (e : Frame β k j u H P) (m : ℕ) (r : 0 < s) :
    let Z := den H d m (s-1) s
    let F := lattice β k j u m s
    energy s F = pairing H (m+2*s) (2*s-1) (pulse H P s) (pulse H P s) / Z ∧
    speed s F = pairing H (m+2*s) (2*s-1) (pulse H P s) (H.T^1 * P) / Z ∧
    F (2*s) = pairing H (m+2*s) (2*s-1) (H.T^1 * P) (H.T^1 * P) / Z := by
  dsimp only [energy,speed]
  rw [e.edge m (by omega : 2*s-1 ≤ 4*s-1) r,e.edge m (by omega : 2*s ≤ 4*s-1) r,
    e.edge m (by omega : 2*s-2 ≤ 4*s-1) r,← edge_trace,← edge_trace,← edge_trace,
    pulse_norm,pulse_test,test_cost]
  rw [show m+(4*s-1-(2*s-2))+1=m+2*s+2 by omega,show 2*s-2+1=2*s-1 by omega,
    show m+(4*s-1-2*s)+1=m+2*s by omega,show 2*s+1=2*s-1+2 by omega,
    show m+(4*s-1-(2*s-1))+1=m+2*s+1 by omega]
  simp only [← add_div,← mul_div_assoc,← sub_div,and_self]

lemma normalized_sq {z x y : ℝ} (h : 0 < z) (a : x^2 ≤ z*y) :
    (x/z)^2 ≤ y/z := by
  rw [div_pow,div_le_div_iff₀ (pow_pos h _) h]
  linarith only [mul_le_mul_of_nonneg_right a h.le]

theorem lattice_sq (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u : Word A B d) (m : ℕ) (r : 0 < s) :
    speed s (lattice β k j u m s)^2 ≤ energy s (lattice β k j u m s) := by
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  obtain ⟨y,x,b⟩ := e.pulse_at m r
  have l : lattice β k j u m s (2*s) ≤ 1 := approx_le p k j u _ _
  have h := e.pos p m (s-1) s
  rw [b,div_le_one h] at l
  rw [y,x]
  exact normalized_sq h (capped _ _ _ _ _ h l)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
