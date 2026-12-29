import StripCutWordBandEventL2WilsonDispLocal
/-! A positive mass of bounded total dispersion forces one deterministic pair of long, oppositely directed staples to align at precision inversely proportional to the number of edges. -/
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
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}
variable [IsFiniteMeasure μ₀] {E : Finset (Plane.Edge N)}

def aligned (r : ℕ) (e : Plane.Edge N) (i j : Fin (r+1)) (n : ℕ) (M : ℝ) :=
  {X | (n:ℝ)*deficit r e (i,true) (j,false) X ≤ 32*M}

theorem alignment (r : ℕ) (u : E.Nonempty) (p : 0 < M) :
    ∃ e ∈ E, ∃ i j : Fin (r+1), r ≤ 2*i.val ∧ r ≤ 2*j.val ∧
      μ₀.real (below r E M)/2 ≤ μ₀.real (aligned r e i j E.card M) := by
  let ν := μ₀.restrict (below r E M)
  obtain ⟨e,h,i,j,a,b,q⟩ := pick_opposite (μ₀:=ν) u r
  refine ⟨e,h,i,j,a,b,?_⟩
  let f := fun X => (E.card : ℝ)*deficit r e (i,true) (j,false) X
  have m : Measurable f := (continuous_const.mul (deficit_cont r e (i,true) (j,false))).measurable
  have l : Integrable f ν := (deficit_int _ _ _ _).const_mul _
  have d : (∫ X, f X ∂ν) ≤ 16*M*ν.real Set.univ := by
    dsimp only [f,ν] at q ⊢
    rw [integral_const_mul,measureReal_restrict_apply_univ]
    rw [mul_assoc]
    exact q.trans (mul_le_mul_of_nonneg_left (restrict_cost r E M) (by norm_num))
  have v := half_event m (fun X => mul_nonneg (Nat.cast_nonneg _) (deficit_nn _ _ _ _ _))
    l (by positivity) d
  dsimp only [ν] at v
  rw [measureReal_restrict_apply_univ,measureReal_restrict_apply' (below_meas _ _ _),
    show 2*(16*M) = 32*M by ring] at v
  exact v.trans (measureReal_mono Set.inter_subset_left)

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
