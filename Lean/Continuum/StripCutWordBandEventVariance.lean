import StripCutWordBandEventSandwich
/-! One-point variance bounds for the signed law. This uses positivity on a slice and keeps the exact normalization. -/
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

def marked (β : ℝ) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :=
  (entryWord β k (single A B u) (blank A B 0) m n).re

def variance (β : ℝ) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :=
  marked β k (u.mul u) m n - marked β k u m n ^ 2

lemma marked_eq (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B) {l a : ℕ} (e : m+n=l+a) :
    marked β k u m n = marked β k u l a :=
  congrArg Complex.re (blank_eq p k _ e)

lemma marked_limit (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :
    Tendsto (fun j => approxMark β k j u m n) atTop (𝓝 (marked β k u m n)) :=
  Complex.continuous_re.continuousAt.tendsto.comp (word_limit p k _ _ m n)

theorem sandwich (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :
    let a := marked β k u m n
    let b := (entryWord β k (single A B u) (single A B u) m n).re
    let c := marked β k (u.mul u) m n
    a^2 ≤ b ∧ b ≤ c ∧ c ≤ a := by
  have x := marked_limit p k u m n
  have z := marked_limit p k (u.mul u) m n
  have y := Complex.continuous_re.continuousAt.tendsto.comp
    (word_limit p k (single A B u) (single A B u) m n)
  have h (j : ℕ) := finite_sandwich p k j u m n
  exact ⟨le_of_tendsto_of_tendsto (x.pow 2) y (.of_forall fun j => (h j).1),
    le_of_tendsto_of_tendsto y z (.of_forall fun j => (h j).2.1),
    le_of_tendsto_of_tendsto z x (.of_forall fun j => (h j).2.2)⟩

theorem variance_bounds (p : 0 ≤ β) (k : ℤ) (u : SliceTest A B) (m n : ℕ) :
    0 ≤ variance β k u m n ∧ variance β k u m n ≤ 1/4 := by
  obtain ⟨a,b,c⟩ := sandwich p k u m n
  unfold variance
  exact ⟨sub_nonneg.mpr (a.trans b),by nlinarith only [c,sq_nonneg (marked β k u m n-1/2)]⟩

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
