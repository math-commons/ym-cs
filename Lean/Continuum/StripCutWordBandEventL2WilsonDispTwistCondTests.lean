import StripCutWordBandEventL2WilsonDispTwistCondBeyond
/-! Two local criteria for exact rank one at arbitrary integer level. -/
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
namespace Conditional
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {o : Fin 2}
theorem non_scalar_tail (w : Scales α R g L ψ φ) (u : ∀ i, 0 < Z i) (v : ∀ i, 0 < P i ∨ 0 < Q i)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀) (h : ¬ ScalarSpace A₀) :
    ∃ i ε, 0 < ε ∧ ∀ᶠ a in atTop, ∀ B : ℝ, ∀ᶠ t in atTop,
      ε ≤ tailAt g k α R L Z ψ φ i (along P i) a t B := by
  obtain ⟨i,x,p,e⟩ := non_scalar w u d h
  refine ⟨i,x/2,by positivity,?_⟩
  filter_upwards [e] with a r
  intro B
  filter_upwards [r,(cutoff_grow w (along_pos (v i)) (Z i) p).eventually
    (eventually_ge_atTop B)] with t f b
  exact (f (along P i)).projected B b

theorem small_tail_rank (w : Scales α R g L ψ φ) (u : ∀ i, 0 < Z i) (v : ∀ i, 0 < P i ∨ 0 < Q i)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀) (s : SmallTails g k α R L P Z ψ φ) :
    ScalarSpace A₀ := by
  by_contra h
  obtain ⟨i,ε,b,y⟩ := non_scalar_tail w u v d h
  obtain ⟨_,⟨B,z⟩,a⟩ := ((s i ε b).and_eventually y).exists
  obtain ⟨_,l,r⟩ := (z.and_eventually (a B)).exists
  exact l.not_ge r

theorem small_cost_rank (w : Scales α R g L ψ φ) (u : ∀ i, 0 < Z i)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀) (s : Subcritical g k α R L P Q Z ψ φ) :
    ScalarSpace A₀ := by
  by_contra h
  obtain ⟨i,x,p,e⟩ := non_scalar w u d h
  let r := price (budget R g (Z i))
  have b : 0 < r := price_pos _
  have j := s i x p (r*x^3/haarCost) (div_pos (mul_pos b (pow_pos p _)) haarCost_pos)
  obtain ⟨a,l,f⟩ := (j.and_eventually e).exists
  obtain ⟨t,q,y⟩ := (l.and_eventually f).exists
  let n := edgeScale α R P Q i (ψ t) (along P i)
  have z : scale3 n * r * x^3 ≤ haarCost *
      localCost g k α R L Z ψ φ i (along P i) a t n x := (y (along P i)).lower
  have m := mul_lt_mul_of_pos_left q haarCost_pos
  refine z.not_gt (m.trans_eq ?_)
  change haarCost * (scale3 n * (r*x^3/haarCost)) = _
  field_simp [haarCost_pos.ne']

end Conditional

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
