import StripCutWordBandEventL2Circle
/-! A Hermitian slice reads the same diagonal from either free arc. Combining reflection and midpoint convexity gives exact monotonicity up to half the circle. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

open Matrix

lemma flip (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (m n : ℕ) :
    corr β k u m n = corr β k u n m := by
  apply tendsto_nhds_unique _ (corr_limit p k u n m)
  refine (corr_limit p k u m n).congr' (.of_forall fun j => ?_)
  obtain ⟨H,e,P,_,l,_,_,q⟩ := squares p k A B j
  have a : Frame β k j u H (P (u 0)) := by
    refine ⟨e,fun x y => ?_⟩
    have b := q (u 0) (u 0) x y
    rwa [single_word] at b
  change (approxWord β k j u u m n).re = (approxWord β k j u u n m).re
  rw [diagonal_read a,diagonal_read a,
    show size 0 (m+1) (n+1)=size 0 (n+1) (m+1) by unfold size; omega]
  have b : reflected H (P (u 0)) (m+1) (n+1) =
      reflected H (P (u 0)) (n+1) (m+1) := by
    rw [reflected,reflected,(l _).1.eq,Matrix.mul_assoc _ (H.T^(n+1)),
      Matrix.mul_assoc (H.T^(n+1)*_) (H.T^(m+1)),trace_mul_comm]
  rw [b]

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
