import StripCutWordBandLocalSurvey
/-! A discrete version of Fable's B1 mechanism, valid for arbitrary finite-width probes. The two local estimates are hypotheses. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

lemma micro_rate (δ C : ℝ) (e : 0 < δ) : ∃ K : ℝ, 0 < K ∧ C ≤ K*δ/4 := by
  refine ⟨max 1 (4*C/δ),lt_max_of_lt_left one_pos,?_⟩
  have h := (div_le_iff₀ e).mp (le_max_right (1:ℝ) (4*C/δ))
  linarith only [h]

theorem b_one (d : Original g k U H₀ ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H₀ i))
    (e : 0 < δ) (b : MicroBounds g k U H₀ ψ φ i δ C) :
    Excited A := by
  obtain ⟨_,u⟩ := d.unified
  have v : Scales α R g L ψ φ := ⟨p,z,a,q,l,u.mesh,u.volume⟩
  obtain ⟨K,c,y⟩ := micro_rate δ C e
  have r := (survey d p z q a l w).norm_of_micro v e.le c y b
  refine ⟨_,P_center (origin A (i+1)),?_⟩
  by_contra! t
  rw [le_antisymm t (norm_nonneg _)] at r
  linarith only [r,retained_pos e K]

theorem rectangle_b_one {X Y S : ℕ → ℝ}
    (d : Original g k (Rectangle.thick α R L X Y S) (fun _ => 0) ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop)
    (e : 0 < δ)
    (b : MicroBounds g k (Rectangle.thick α R L X Y S) (fun _ => 0) ψ φ i δ C) :
    Excited A := by
  refine b_one d p z q a l (fun _ => ?_) e b
  simpa [Width,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
