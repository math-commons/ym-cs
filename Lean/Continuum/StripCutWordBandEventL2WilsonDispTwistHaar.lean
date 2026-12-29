import StripCutWordBandEventL2WilsonDispMovePhysical
import GibbsReplace
/-! Multiplying one link by a continuous function of the other links preserves product Haar. -/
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
variable [Fintype I] [DecidableEq I] {p : ℕ → I} {V : SU}

def pivot (e : I) (A : (I → SU) → SU) (U : I → SU) :=
  update U e (A U * U e)

omit [Fintype I] in
lemma pivot_cont {A : (I → SU) → SU} (e : I) (a : Continuous A) :
    Continuous (pivot e A) := by
  apply continuous_pi
  intro i
  by_cases h : i = e
  · subst i
    simp only [pivot,update_self]
    exact a.mul (continuous_apply _)
  simp only [pivot,update_of_ne h]
  exact continuous_apply _

abbrev priorI (I : Type) [Fintype I] := Measure.pi (fun _ : I => Torus.haar)

theorem pivot_integral {A : (I → SU) → SU} (e : I) (a : Continuous A) (b : Avoids A e)
    (f : (I → SU) → ℝ) (h : Continuous f) :
    (∫ U, f (pivot e A U) ∂priorI I) = ∫ U, f U ∂priorI I := by
  have S (g : (I → SU) → ℝ) (v : Continuous g) :=
    Gibbs.resample (fun _ : I => Torus.haar) Torus.haar e (fun _ => Torus.haar) rfl
      (fun _ _ => rfl) (h:=g) (v.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine (S _ (h.comp (pivot_cont e a))).trans (Eq.trans ?_ (S f h).symm)
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [comp_apply,pivot,b U,update_self,update_idem]
  exact integral_mul_left_eq_self (fun z => f (update U e z)) (A U)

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
