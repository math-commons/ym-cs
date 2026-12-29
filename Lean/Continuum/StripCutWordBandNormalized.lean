import StripCutWordBandThreeSums
/-! The comparison survives the common partition normalization on the polynomial trace. -/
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
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

lemma lattice_compare (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u : Word A B d) (m : ℕ) (r : 0 < s) :
    Comparison s (lattice β k j u m s) := by
  obtain ⟨H,P,e⟩ := frame_exists p k j u
  have h := edge_compare P m r
  have v := (e.pos p m (s-1) s).le
  constructor
  all_goals
    simp only [speed,energy,e.edge m (by omega : 2*s-1 ≤ 4*s-1) r,
      e.edge m (by omega : 3*s-1 ≤ 4*s-1) r,e.edge m (by omega : s-1 ≤ 4*s-1) r,
      e.edge m (by omega : 2*s ≤ 4*s-1) r,e.edge m (by omega : 2*s-2 ≤ 4*s-1) r,
      ← sub_div,← mul_div_assoc,← add_div]
  · exact div_le_div_of_nonneg_right h.ahead v
  · exact div_le_div_of_nonneg_right h.behind v
  · exact div_le_div_of_nonneg_right h.smooth v

theorem short_compare (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m : ℕ) (r : 0 < s) :
    Comparison s (short β k u m s) := by
  have t := short_limit p k u m s
  have h := ((t (2*s-1)).sub (t (2*s))).const_mul (s:ℝ)
  have y := fun j => lattice_compare p k j u m r
  constructor
  · exact le_of_tendsto_of_tendsto ((t _).sub (t _)) h (.of_forall fun j => (y j).ahead)
  · exact le_of_tendsto_of_tendsto h ((t _).sub (t _)) (.of_forall fun j => (y j).behind)
  · exact le_of_tendsto_of_tendsto ((((t _).add (t _)).sub ((t _).const_mul 2)).const_mul ((s:ℝ)^2))
      (((t _).add (t _)).sub ((t _).const_mul 2)) (.of_forall fun j => (y j).smooth)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
