import StripCutWordBandEventFixedBest
/-! For one slice a gauge-invariant event attains exactly half of the total variation, with positive orientation. -/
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

theorem invariant_optimum (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (m r : ℕ) (z : 0 < s) :
    ∃ f, Observable (dim 1 A B) f ∧
      slopeAt β k u m s r (single A B f) = tv (responseMeasure β k u m s r) / 2 := by
  have w := response_represents p k u m s r
  have a (f : SliceTest A B) :
      slopeAt β k u m s r (single A B (averaged (dim 1 A B) f)) =
      slopeAt β k u m s r (single A B f) := by
    have b (g : SliceTest A B) :
        Function.update (blank A B 0) 0 g = single A B g := by
      funext i
      rw [show i = 0 by omega,Function.update_self]
      rfl
    rw [← b,← b,slope_average p]
  obtain ⟨h,S,b,c⟩ := optimal_value p k u m r z
  have e (f : SliceTest A B) :
      |slopeAt β k u m s r (single A B f)| ≤ |slopeAt β k u m s r (single A B (flag S b))| :=
    (h _).trans (c.ge.trans (le_abs_self _))
  obtain ⟨f,l,y⟩ := fixed_extremum (N:=dim 1 A B) w a e
  exact ⟨f,l,y.trans c⟩

lemma fixed_criterion (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (m r : ℕ) (z : 0 < s) :
    κ ≤ tv (responseMeasure β k u m s r)/2 ↔ ∃ f, Observable (dim 1 A B) f ∧
      κ ≤ slopeAt β k u m s r (single A B f) := by
  constructor
  · intro h
    obtain ⟨f,b,y⟩ := invariant_optimum p k u m r z
    exact ⟨f,b,h.trans_eq y.symm⟩
  rintro ⟨f,_,y⟩
  exact y.trans ((le_abs_self _).trans ((optimal_value p k u m r z).1 _))

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
