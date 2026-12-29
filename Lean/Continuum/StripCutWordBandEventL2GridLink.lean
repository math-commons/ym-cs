import StripCutWordBandEventL2Grid
/-! Compare each delayed energy with a second difference on a single shared time grid. Keep the original physical circumference. -/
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

variable {T : ℕ}

theorem energy_grid (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (z : 0 < s)
    (h : T=m+2*r*s+4*s) :
    energy s (advanced β k u m s r) ≤ curvatureAt (sample β k u T s) (2*r) := by
  apply (advanced_compare p k u m r z).1.smooth.trans
  apply le_of_eq
  simp only [advanced,curvatureAt,sample,corr,Nat.add_mul,one_mul]
  congr 4 <;> omega

theorem budget (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (z : 0 < s)
    (l : 8*n*s+4*s ≤ T) (P : ℕ → ℝ)
    (e : ∀ r < n, P r ≤ energy s (advanced β k u (T-4*s-2*(2*r)*s) s (2*r))) :
    (∑ r ∈ Finset.range n, (4*(r:ℝ)+1)*P r) ≤ variance β k (u 0) (T-1) 0 := by
  have a (r : ℕ) (x : r < n) : P r ≤ curvatureAt (sample β k u T s) (4*r) := by
    rw [show 4*r=2*(2*r) by omega]
    have y : 2*(2*r)*s ≤ 8*n*s := Nat.mul_le_mul_right _ (by omega)
    exact (e r x).trans (energy_grid p k u z (by omega))
  have b : 2*((4*n+2)*s) ≤ T := by
    rw [show 2*((4*n+2)*s)=8*n*s+4*s by ring]
    exact l
  have c (j : ℕ) (y : j < 4*n) : 0 ≤ curvatureAt (sample β k u T s) j := by
    apply sample_bend p k u z
    exact le_trans (Nat.mul_le_mul_right _ (by omega : j+3 ≤ 4*n+2)) (by omega)
  have d := sparse _ _ n c (sample_down p k u z b) a
  apply d.trans
  apply sub_le_sub
  · exact (interval p k u z (by simp; omega : (0+1)*s ≤ T)).2
  have y : (4*n+1)*s ≤ (4*n+2)*s := Nat.mul_le_mul_right _ (by omega)
  exact (interval p k u z (by omega : (4*n+1)*s ≤ T)).1

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
