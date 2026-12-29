import StripCutWordBandEventL2WilsonDispTwistFisherSubdivide
/-! Rotation estimates can be required at an arbitrarily small angle on each finite lattice. -/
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

variable {p : ℕ → Site N × Axis} {a : Axis} {V : SU}
variable {F H : Field N → ℝ} {L : Field N → SU} {μ : Measure SU}
variable {T S : Field N → Field N} {u : ℝ}
variable {A : SU → Field N → Field N}

lemma finer {X ε : ℝ} (v : V ∈ nearId) (b : 0 < C) (a : X*(1-halfTrace V) ≤ C)
    (q : 0 < ε) :
    ∃ (j : ℕ) (W : SU), W^(2^j:ℕ) = V ∧ 1-halfTrace W < ε ∧
      (4:ℝ)^j*X*(1-halfTrace W) ≤ 2*C := by
  obtain ⟨j,r⟩ := pow_unbounded_of_one_lt (1/ε) (show (1:ℝ) < 4 by norm_num)
  have e : X/(2*C)*(1-halfTrace V) ≤ halfTrace V := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change 1/2 < halfTrace V at v
    linarith only [a,mul_lt_mul_of_pos_left v b]
  obtain ⟨W,h,_,f⟩ := refined_root v j (a:=max 1 (X/(2*C))) (by
    have l := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds V))
    rw [max_mul_of_nonneg _ _ l,one_mul]
    change 1/2 < halfTrace V at v
    exact max_le (by linarith) e)
  rw [← pow_mul,mul_comm j,pow_mul,show (2:ℝ)^2 = 4 by norm_num] at f
  have p := f.trans ((le_abs_self _).trans (half_bounds W))
  rw [mul_assoc,max_mul_of_nonneg _ _
    (mul_nonneg (by positivity) (sub_nonneg.mpr ((le_abs_self _).trans (half_bounds _)))),
    one_mul,max_le_iff,div_mul_eq_mul_div,div_le_one (by positivity)] at p
  refine ⟨j,W,h,?_,by linarith only [p.2]⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 4^j)
  exact p.1.trans_lt ((div_lt_iff₀ q).mp r)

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
