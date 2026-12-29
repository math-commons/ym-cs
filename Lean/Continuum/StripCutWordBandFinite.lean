import StripCutWordBandFrame
/-! Finite comparison of the normalized band weight with an early drop and a curvature on the same signed trace. -/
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

def mass (H : Panel) (P : WilsonSlice.Mat H.J) (d m n s : ℕ) (η : ℝ) :=
  total H P m n s (inside η) / den H d m n s

def hit (β : ℝ) (k : ℤ) (j : ℕ) (u : Word A B d)
    (m n s : ℕ) (η κ : ℝ) :=
  ∃ H : Panel, ∃ P : WilsonSlice.Mat H.J, Frame β k j u H P ∧ κ ≤ mass H P d m n s η

theorem Frame.catch (e : Frame β k j u H P) (p : 0 ≤ β) (h : 0 ≤ η) (q : η ≤ 1)
    (m n s : ℕ) :
    poly β k j u m n s 2 1 - poly β k j u m n s 0 3 ≤ mass H P d m n s η + 3*η := by
  let f := poly β k j u m n s
  have y : f 2 1 - f 0 3 ≤ mass H P d m n s η + η*f 3 0 + 2*η*f 2 1 := by
    unfold f mass
    rw [e.moment _ _ _ 2 1 rfl,e.moment _ _ _ 0 3 rfl,e.moment _ _ _ 3 0 rfl,
      ← sub_div,← mul_div_assoc,← mul_div_assoc,← add_div,
      ← add_div]
    exact div_le_div_of_nonneg_right (upper P m n s h q) (e.pos p m n s).le
  have a : f 3 0 ≤ 1 := approx_le p k j u _ _
  have b : f 2 1 ≤ 1 := approx_le p k j u _ _
  exact y.trans (by linarith only [mul_le_mul_of_nonneg_left a h,mul_le_mul_of_nonneg_left b h])

theorem Frame.curve (e : Frame β k j u H P) (p : 0 ≤ β) (h : 0 ≤ η)
    (m n s : ℕ) :
    η^2 * mass H P d m n s η ≤
      poly β k j u m n s 2 1 + poly β k j u m n s 0 3 - 2*poly β k j u m n s 1 2 := by
  rw [mass,e.moment _ _ _ 2 1 rfl,e.moment _ _ _ 0 3 rfl,e.moment _ _ _ 1 2 rfl,
    ← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div]
  exact div_le_div_of_nonneg_right (lower P m n s h) (e.pos p m n s).le

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
