import StripCutWordBandEventL2WilsonDispBounds
/-! Resampling a single coordinate in the uniform measure on assignments preserves every real observable. The proof uses a finite involution. -/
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

open Function
variable [DecidableEq I]

def exchangeAt (i : I) (p : (I → J) × J) : (I → J) × J := (update p.1 i p.2,p.1 i)

omit [Fintype J] in
lemma exchange_twice (i : I) : Involutive (exchangeAt (J:=J) i) := by
  rintro ⟨s,z⟩
  simp [exchangeAt,update_idem,update_eq_self]

variable [Fintype I] [Nonempty J]

theorem resample (i : I) (f : (I → J) → ℝ) :
    mean f = mean (fun s => mean fun j => f (update s i j)) := by
  let E := (exchange_twice (J:=J) i).toPerm
  have d := Equiv.sum_comp E (fun p => f p.1)
  change (∑ p : (I → J) × J, f (update p.1 i p.2)) = _ at d
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at d
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at d
  have q : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  simp only [mean,← Finset.sum_div,d,mul_div_cancel_left₀ _ q.ne']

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
