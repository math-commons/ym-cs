import StripCutWordBandEventL2WilsonDispTwistFisherFindings
/-! Finite-cutoff implication with explicit constants and no regularity assumption on the likelihood. -/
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
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Fisher
open Conditional Block
variable {k : ℤ}

variable {A m l : ℕ} {x : Plane.Base (dim 1 A A)} {o : Fin 2}
variable {u : ℝ} {V : SU}

theorem finite (g : 0 ≤ β) (y : Close (Conditional.marginal β k m l (basedStrip x o (2^j))) (2^j) n u C V)
    (q : 2^j < A) (b : 0 < C) (h : 0 < u) (v : 0 < n) (e : 4*C ≤ n)
    (r : Block.priceAt β (2^j) V ≤ 1/2)
    (w : 12*β*((2^j:ℕ):ℝ) ≤ rate u C*n*((2^j:ℕ):ℝ)^2) :
    Outcome β k A m l x o (2^j) n u C := by
  obtain ⟨s,t⟩ := route m l x o q
  have p := close_near y.toSignal (by positivity) e v
  have c := (loopAt_cont A m l x o (2^j)).measurable
  have a := (based_cont x o (2^j)).measurable
  have f : ∀ F, Model β F (loopAt A m l x o (2^j)) (Conditional.marginal β k m l (basedStrip x o (2^j))) →
      Rough (liftWeight β F) (rail A m l x o) (2^j) n (rate u C) :=
    fun _ z => y.toSignal.rough z s.simple c t h b p
  refine ⟨V,y,result g a s t r y.toSignal,?_,?_⟩
  · intro F z
    exact ⟨f F z,forced z s g (f F z).1 w,y.toSignal.fall z s c t g r⟩
  intro R z
  have i := as_model g a z
  apply sharp g a z.1.meas z.2 t (by unfold rate; positivity)
  rw [div_mul_eq_mul_div]
  exact forced i s g (f _ i).1 w

end Fisher

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
