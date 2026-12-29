import StripCutWordBandEventOptimizer
/-! Two slices can come from different meshes or field spaces. The only matching requirement for subtraction is the target measurable space. -/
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

variable {ν₁ ν₂ : SignedMeasure X} {L R : Mask X → ℝ}

theorem Represents.difference (l : Represents L ν₁) (r : Represents R ν₂)
    {c : ℝ} (p : 0 ≤ c) :
    Represents (fun f => c*(L f-R f)) (c • (ν₁-ν₂)) := by
  obtain ⟨x,u⟩ := l.cap
  obtain ⟨y,v⟩ := r.cap
  refine ⟨?_,⟨c*(x+y),?_⟩,?_⟩
  · intro f b g h
    dsimp only
    rw [mul_left_comm, mul_sub,l.mid f b g h,r.mid f b g h]
    ring
  · intro f
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (u _) (v _))) p
  intro S h
  rw [l.event,r.event,smul_apply,sub_apply,smul_eq_mul]

lemma Represents.congr (l : Represents L ν₁) (e : ∀ f, R f = L f) :
    Represents R ν₁ := (funext e).symm ▸ l

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
