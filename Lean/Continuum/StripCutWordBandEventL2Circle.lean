import StripCutWordBandEventL2Finite
/-! At any common total length the exact two-copy curve is discretely convex. The reflected trace supplies the same denominator at each point. -/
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
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

def corr (β : ℝ) (k : ℤ) (u : Word A B d) (m n : ℕ) :=
  (entryWord β k u u m n).re

lemma diagonal_read {P : WilsonSlice.Mat H.J} (e : Frame β k j u H P) (m n : ℕ) :
    (approxWord β k j u u m n).re =
      (reflected H P (m+1) (n+1)).re / (H.T ^ size d (m+1) (n+1)).trace.re := by
  rw [approxWord,← e.match_word,e.read _ (size_pos _ _ _),Complex.ofReal_re,
    reflected_real,← Complex.ofReal_div,orient_real,Complex.ofReal_re,Complex.ofReal_re]

lemma corr_limit (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m n : ℕ) :
    Tendsto (fun j => (approxWord β k j u u m n).re) atTop (𝓝 (corr β k u m n)) :=
  Complex.continuous_re.continuousAt.tendsto.comp (word_limit p k u u m n)

theorem convex (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m n s : ℕ) :
    2*corr β k u (m+s) (n+s) ≤ corr β k u (m+2*s) n + corr β k u m (n+2*s) := by
  apply le_of_tendsto_of_tendsto ((corr_limit p k u (m+s) (n+s)).const_mul 2)
    ((corr_limit p k u (m+2*s) n).add (corr_limit p k u m (n+2*s)))
  refine .of_forall fun j => ?_
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  have y := pairing_nn H (comm H P s) (m+1) (n+1)
  rw [comm_square] at y
  have z : 0 < (H.T ^ size d (m+s+1) (n+s+1)).trace.re := by
    rw [e.read _ (size_pos _ _ _),Complex.ofReal_re]
    exact signed_pos p _ _ _
  dsimp only
  rw [diagonal_read e,diagonal_read e,diagonal_read e,
    show size d (m+2*s+1) (n+1)=size d (m+s+1) (n+s+1) by unfold size; omega,
    show size d (m+1) (n+2*s+1)=size d (m+s+1) (n+s+1) by unfold size; omega,
    ← add_div,← mul_div_assoc,add_right_comm m s 1,add_right_comm n s 1,
    add_right_comm m (2*s) 1,add_right_comm n (2*s) 1]
  rw [add_right_comm m s 1,add_right_comm n s 1] at z
  exact div_le_div_of_nonneg_right (sub_nonneg.mp y) z.le

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
