import StripCutWordBandCrossFrame
/-! One arbitrary bounded comparison word per cutoff is admissible. No subsequence or continuum law for that word is required. -/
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

lemma lattice_cross (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u v : Word A B d) (m : ℕ) (z : 0 < s) :
    speed s (mixedEdge β k j u v m s)^2 ≤ energy s (lattice β k j u m s) := by
  obtain ⟨H,P,Q,w,f,e⟩ := joint_exists p k j u v
  have b := (f.pulse_at m z).2.2
  have l : lattice β k j v m s (2*s) ≤ 1 := approx_le p k j v _ _
  have h := w.pos p m (s-1) s
  rw [b,div_le_one h] at l
  rw [e.test w m z,(w.pulse_at m z).1]
  exact normalized_sq h (capped _ _ _ _ _ h l)

def compareAt (β : ℝ) (k : ℤ) (u v : Word A B d) (m s r t : ℕ) :=
  (entryWord β k u v (m+(4*s-1-t)) (2*r*s+t)).re

lemma cross_limit (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (m s t : ℕ) :
    Tendsto (fun j => mixedEdge β k j u v m s t) atTop
      (𝓝 (compareAt β k u v m s 0 t)) := by
  simp only [compareAt,mixedEdge,mul_zero,zero_mul,zero_add]
  exact Complex.continuous_re.continuousAt.tendsto.comp (word_limit p k u v _ _)

theorem cross_zero (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (m : ℕ) (z : 0 < s) :
    speed s (compareAt β k u v m s 0)^2 ≤ energy s (short β k u m s) := by
  have t := cross_limit p k u v m s
  exact le_of_tendsto_of_tendsto ((((t _).sub (t _)).const_mul (s:ℝ)).pow 2)
    (energy_limit p k u m s) (.of_forall fun j => lattice_cross p k j u v m z)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
