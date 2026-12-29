import StripCutWordBandFinite
/-! Remove the polynomial approximation at fixed signed cutoff. The exponential comparison uses a common box for all four readings. -/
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

def exactValue (β : ℝ) (k : ℤ) (u : Word A B d) (m n s x y : ℕ) :=
  (entryWord β k u u (m+x*s) (n+y*s)).re

lemma poly_limit (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m n s x y : ℕ) :
    Tendsto (fun j => poly β k j u m n s x y) atTop (𝓝 (exactValue β k u m n s x y)) :=
  Complex.continuous_re.continuousAt.tendsto.comp (word_limit p k u u _ _)

theorem detect_band (p : 0 ≤ β) (h : 0 ≤ η) (q : η ≤ 1)
    (v : κ+3*η < exactValue β k u m n s 2 1 - exactValue β k u m n s 0 3) :
    ∀ᶠ j in atTop, hit β k j u m n s η κ := by
  have a := (poly_limit p k u m n s 2 1).sub (poly_limit p k u m n s 0 3)
  filter_upwards [a.eventually (lt_mem_nhds v)] with j r
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  exact ⟨H,P,e,le_of_lt (lt_of_add_lt_add_right (r.trans_le (e.catch p h q m n s)))⟩

theorem force_signal (p : 0 ≤ β) (h : 0 ≤ η)
    (v : ∀ᶠ j in atTop, hit β k j u m n s η κ) :
    η^2*κ ≤ exactValue β k u m n s 2 1 + exactValue β k u m n s 0 3 -
      2*exactValue β k u m n s 1 2 := by
  refine ge_of_tendsto (((poly_limit p k u m n s 2 1).add
    (poly_limit p k u m n s 0 3)).sub ((poly_limit p k u m n s 1 2).const_mul 2)) ?_
  filter_upwards [v] with j a
  obtain ⟨H,P,e,t⟩ := a
  exact (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans (e.curve p h m n s)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
