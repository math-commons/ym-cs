import StripCutWordBandEventSubtract
/-! The same finite transfer matrix reads three independent words. The norm of the comparison difference uses a mixed two-point value. -/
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
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

variable {P Q : WilsonSlice.Mat H.J}

lemma mixed_cost (e : Joint β k j u v H P Q) (w : Frame β k j u H P)
    (m : ℕ) (r : 0 < s) :
    mixedEdge β k j u v m s (2*s) =
      pairing H (m+2*s) (2*s-1) (H.T^1 * P) (H.T^1 * Q) / den H d m (s-1) s := by
  rw [e.edge w m (by omega : 2*s ≤ 4*s-1) r,pairing_left,pairing_symm H (H.T^1 * P),
    pairing_left,pairing_symm,show m+(4*s-1-2*s)+1=m+2*s by omega,
    show 2*s-1+1+1=2*s+1 by omega]

theorem three_words (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u v w : Word A B d)
    (m : ℕ) (r : 0 < s) (c : ℝ) :
    let M := fun (a b : Word A B d) => mixedEdge β k j a b m s
    (speed s (M u v) - c*speed s (M u w))^2 ≤
      (M v v (2*s) - 2*c*M v w (2*s) + c^2*M w w (2*s)) * energy s (lattice β k j u m s) := by
  obtain ⟨H,e,T,_,y⟩ := realize_words p k A B j
  let D := chain T d
  have f (a : Word A B d) : Frame β k j a H (D a) := ⟨e,y d a a⟩
  have g (a b : Word A B d) : Joint β k j a b H (D a) (D b) := y d a b
  dsimp only
  rw [(g u v).test (f u) m r,(g u w).test (f u) m r,
    mixed_cost (g v v) (f v) m r,mixed_cost (g v w) (f v) m r,mixed_cost (g w w) (f w) m r,
    ((f u).pulse_at m r).1]
  exact subtract _ _ _ _ _ _ c ((f u).pos p m (s-1) s)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
