import StripCutWordBandEnergyGap
/-! The variational maximum is attained at the scaled commutator in every transfer frame and at every nonnegative even delay. -/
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

def score (H : Panel) (P Q : WilsonSlice.Mat H.J) (d m s r : ℕ) :=
  gain H (m+2*s) (s-1+2*r*s+s) (pulse H P s) Q / den H d m (s-1+2*r*s) s

lemma Frame.attain (e : Frame β k j u H P) (m r : ℕ) (z : 0 < s) :
    score H P (pulse H P s) d m s r =
      energy s (delayed β k j u m (2*r*s) s) := by
  rw [score,e.delayed_energy _ _ z,← expand_cost _ _ _ z,gain]
  congr 1
  ring

lemma Frame.upper_score (e : Frame β k j u H P) (p : 0 ≤ β)
    (Q : WilsonSlice.Mat H.J) (m r : ℕ) (z : 0 < s) :
    score H P Q d m s r ≤ energy s (delayed β k j u m (2*r*s) s) := by
  rw [score,e.delayed_energy _ _ z,← expand_cost _ _ _ z]
  exact div_le_div_of_nonneg_right ((dual_attained _ _ _ _ _).mpr ⟨Q,le_rfl⟩)
    (e.pos p _ _ _).le

def earns (β : ℝ) (k : ℤ) (j : ℕ) (u : Word A B d) (m s r : ℕ) (κ : ℝ) :=
  ∃ H : Panel, ∃ P Q : WilsonSlice.Mat H.J, Frame β k j u H P ∧ κ ≤ score H P Q d m s r

theorem earns_iff (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u : Word A B d)
    (m r : ℕ) (z : 0 < s) (κ : ℝ) :
    earns β k j u m s r κ ↔ κ ≤ energy s (delayed β k j u m (2*r*s) s) := by
  constructor
  · rintro ⟨_,_,Q,e,h⟩
    exact h.trans (e.upper_score p Q m r z)
  intro h
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  exact ⟨H,P,pulse H P s,e,by rw [e.attain m r z]; exact h⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
