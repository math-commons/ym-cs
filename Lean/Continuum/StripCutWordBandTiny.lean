import StripCutWordBandLongBounds
/-! Eliminate the polynomial degree at fixed mesh. Vanishing is required for the same earlier time-two band regardless of which late increment tests it. -/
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

variable {l v q : ℝ} {r : ℕ}

def Tiny (β : ℝ) (k : ℤ) (u : Word A B d) (m n s : ℕ) (l v κ : ℝ) :=
  ∀ᶠ j in atTop, ∀ (H : Panel) (P : WilsonSlice.Mat H.J),
    Frame β k j u H P → sector H P d m n s l v < κ

theorem tiny_of_late (p : 0 ≤ β) (h : 0 ≤ l) (b : v ≤ 1)
    (y : 0 < l^r*(1-v)^2)
    (a : exactValue β k u m (n+r*s) s 2 1 + exactValue β k u m (n+r*s) s 0 3 -
      2*exactValue β k u m (n+r*s) s 1 2 < l^r*(1-v)^2*κ) :
    Tiny β k u (m+r*s) n s l v κ := by
  have t := ((poly_limit p k u m (n+r*s) s 2 1).add
    (poly_limit p k u m (n+r*s) s 0 3)).sub ((poly_limit p k u m (n+r*s) s 1 2).const_mul 2)
  filter_upwards [t.eventually (gt_mem_nhds a)] with j f
  intro H P e
  exact lt_of_mul_lt_mul_left ((e.lower_piece p h b m n s r).trans_lt f) y.le

theorem late_of_tiny (p : 0 ≤ β) (h : 0 ≤ q) (b : q ≤ 1) (z : 0 ≤ ε)
    (a : Tiny β k u (m+r*s) n s (q+ε) (1-ε) κ) :
    exactValue β k u m (n+r*s) s 1 2 - exactValue β k u m (n+r*s) s 0 3 -
      q*(exactValue β k u m (n+r*s) s 2 1 - exactValue β k u m (n+r*s) s 1 2) ≤ ε + κ := by
  have t := poly_limit p k u m (n+r*s) s
  refine le_of_tendsto (((t 1 2).sub (t 0 3)).sub (((t 2 1).sub (t 1 2)).const_mul q)) ?_
  filter_upwards [a] with j f
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  exact (e.upper_piece p h b z m n s r).trans (by gcongr; exact (f H P e).le)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
