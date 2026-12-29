import StripCutWordBandEventL2Wide
/-! The exact large-step comparison for normalized signed words, at every circumference and every scale. -/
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

def second (F : ℕ → ℕ → ℝ) (m n s : ℕ) :=
  F (m+2*s) n + F m (n+2*s) - 2*F (m+s) (n+s)

def approxCorr (β : ℝ) (k : ℤ) (j : ℕ) (u : Word A B d) (m n : ℕ) :=
  (approxWord β k j u u m n).re

lemma second_read {P : WilsonSlice.Mat H.J} (e : Frame β k j u H P) (m n s : ℕ) :
    second (approxCorr β k j u) m n s =
      squareAt H P (m+1) (n+1) s / (H.T ^ size d (m+2*s+1) (n+1)).trace.re := by
  unfold second approxCorr
  rw [diagonal_read e,diagonal_read e,diagonal_read e,
    show size d (m+s+1) (n+s+1)=size d (m+2*s+1) (n+1) by unfold size; omega,
    show size d (m+1) (n+2*s+1)=size d (m+2*s+1) (n+1) by unfold size; omega,
    ← add_div,← mul_div_assoc,← sub_div,squareAt]
  simp only [add_right_comm m (2*s) 1,add_right_comm n (2*s) 1,
    add_right_comm m s 1,add_right_comm n s 1]

lemma second_limit (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m n s : ℕ) :
    Tendsto (fun j => second (approxCorr β k j u) m n s) atTop
      (𝓝 (second (corr β k u) m n s)) :=
  ((corr_limit p k u _ _).add (corr_limit p k u _ _)).sub ((corr_limit p k u _ _).const_mul 2)

theorem stretch (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m n l : ℕ) :
    ((l:ℝ)+1)^2*second (corr β k u) (m+l) (n+l) 1 ≤
      second (corr β k u) m n (l+1) := by
  apply le_of_tendsto_of_tendsto
    ((second_limit p k u (m+l) (n+l) 1).const_mul (((l:ℝ)+1)^2))
    (second_limit p k u m n (l+1))
  refine .of_forall fun j => ?_
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  have y : 0 < (H.T ^ size d (m+2*(l+1)+1) (n+1)).trace.re := by
    rw [e.read _ (size_pos _ _ _),Complex.ofReal_re]
    exact signed_pos p _ _ _
  dsimp only
  rw [second_read e,second_read e,
    show size d (m+l+2*1+1) (n+l+1)=size d (m+2*(l+1)+1) (n+1) by unfold size; omega,
    add_right_comm m l 1,add_right_comm n l 1,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (wide H P (m+1) (n+1) l) y.le

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
