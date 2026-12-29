import StripCutWordBandEventL2WilsonDispTwistBlockSources
/-! Each necessary bend either changes the determinant in the test integral or incurs a large negative-part contribution. -/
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
namespace Block
variable {k : ℤ}

open Conditional
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}
variable {o : Fin 2} {x : Plane.Base (dim 1 A A)} {u : ℝ}

theorem defect_bound (h : Straight p d a) (g : 0 ≤ β) (k : ℤ)
    (c : Continuous L) (n : ℕ) (V : SU) :
    defect β k p d L n V ≤
      test L n (drift β k p d V) + test L n (negativePart β k p d V) := by
  obtain ⟨r,t,b⟩ := source_cont β k p d V
  rw [test,test,← integral_add (test_int c n r) (test_int c n t)]
  refine integral_mono (test_int c n b) ((test_int c n r).add (test_int c n t)) fun U => ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ profile n (L U) from (exp_pos _).le)
  unfold remaining drift negativePart
  rw [sub_eq_add_neg,← mul_neg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) (slack_nn h g V U))

theorem fork (h : Straight p d a) (g : 0 ≤ β) (k : ℤ) (c : Continuous L)
    (e : u ≤ defect β k p d L n V) :
    u/2 ≤ test L n (drift β k p d V) ∨ u/2 ≤ test L n (negativePart β k p d V) := by
  by_contra! t
  linarith only [t.1,t.2,e,defect_bound h g k c n V]

theorem Jump.source {m l : ℕ} (g : 0 ≤ β) (h : Jump β k A m l x o (2^j) n u C K)
    (a : 2^j < A) :
    let p := rail A m l x o
    let L := loopAt A m l x o (2^j)
    ∃ V : SU, (n:ℝ)*((2^j:ℕ):ℝ)^2*(1-halfTrace V) ≤ C ∧
      (n:ℝ)*priceAt β (2^j) V ≤ 6*K*C ∧
      (u/2 ≤ test L n (drift β k p (2^j) V) ∨
        u/2 ≤ test L n (negativePart β k p (2^j) V)) := by
  obtain ⟨V,b,y,e⟩ := h
  exact ⟨V,b,y,fork (route m l x o a).1 g k (loopAt_cont _ _ _ _ _ _) e⟩

end Block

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
