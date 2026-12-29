import StripCutWordBandEventL2TreeZero
import StripCutWordBandEventL2Criterion
/-! A forest-supported first probe has zero information at all delays with room. A family eventually supported on such forests cannot witness positive energy. -/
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

lemma swap_slope (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (m s r : ℕ) :
    slopeAt β k u m s r v = slopeAt β k v m s r u := by
  simp only [slopeAt,speed,compareAt,swap_real p k u v]

def OnTree (u : Word A B 0) :=
  ∃ E, TreeSet (dim 1 A B) E ∧ Uses (dim 1 A B) E (u 0)

theorem tree_first (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) (b : OnTree u) :
    value (baseLaw β k A B m s r) (change β k u m s r) = 0 := by
  obtain ⟨E,h,a⟩ := b
  apply le_antisymm _ (information_nn _ _)
  apply (limit_iff p k u m r z le_rfl).mpr
  intro v
  have y := tree_zero p k v m r z h a
  rw [single_word] at y
  rw [swap_slope p,y,mul_zero]
  norm_num

open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

theorem tree_obstruction (w : Scales α R g L ψ φ) (e : Tests g k V ψ φ A)
    (q : ∀ i, ∀ᶠ a in atTop, ∀ᶠ t in atTop, OnTree (V i (φ a) (ψ t))) :
    ¬ Excited A := by
  intro h
  obtain ⟨j,b,p,f⟩ := e.signal.mp h
  obtain ⟨a,y,l⟩ := ((q j).and f).exists
  obtain ⟨t,v,k₁⟩ := (y.and l).exists
  have d := tree_first (w.beta t) k _ (ticksAt α R (L (φ a)-2*0-4) (ψ t)-1)
    0 (positive_ticks α R 1 (ψ t)) v
  simp only [powerAt,spatialLaw,atScale,reserve,mul_zero,zero_mul,Nat.sub_zero] at k₁
  simp only [change,mul_zero,zero_mul,add_zero] at d
  exact p.not_ge (k₁.trans d.le)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
