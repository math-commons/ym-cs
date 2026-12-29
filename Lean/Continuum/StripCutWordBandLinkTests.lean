import StripCutWordBandUniformGap
/-! All link tests use the original probe widths and the same selected law. None of the required positive lower bounds or decay estimates is assumed here. -/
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

structure LinkTests (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (A : Law) : Prop where
  first : Excited A ↔ Survives g k U H ψ φ speed
  second : Excited A ↔ Survives g k U H ψ φ energy
  mixed : Excited A ↔ ∃ i κ, 0 < κ ∧ Flexible g k U H ψ φ i κ
  test : Excited A ↔ ∃ i κ, 0 < κ ∧ Certificate g k U H ψ φ i κ
  signed : ∀ m, 0 < m → (Gap A m ↔ Decays g k U H ψ φ speed m)
  square : ∀ m, 0 < m → (Gap A m ↔ Decays g k U H ψ φ energy m)
  all : ∀ m, 0 < m → (Gap A m ↔ UniformCross g k U H ψ φ m)
  dual : ∀ m, 0 < m → (Gap A m ↔ Caps g k U H ψ φ m)
  lower : ∀ i κ, 0 ≤ κ → Flexible g k U H ψ φ i κ →
    4*κ^2 ≤ ‖center (origin A (i+1))‖^2
  certified_norm : ∀ i κ, Certificate g k U H ψ φ i κ →
    4*κ ≤ ‖center (origin A (i+1))‖^2

theorem link_tests (d : Original g k U H₀ ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H₀ i)) :
    LinkTests g k U H₀ ψ φ A := by
  obtain ⟨_,u⟩ := d.unified
  have y : Scales α R g L ψ φ := ⟨p,z,a,q,l,u.mesh,u.volume⟩
  have v := late_original d p z q a l w
  have h := d.invariant.2
  obtain ⟨c,e⟩ := v.energy_iff y h
  exact ⟨c,e,v.flexible y h,e.trans y.certificate_iff,fun _ => v.speed_gap y h,
    fun _ => v.energy_gap y h,fun _ => v.uniform_gap y h,
    fun _ b => (v.energy_gap y h b).trans y.cap_iff,
    fun _ _ f j => v.lower_energy y (y.flexible f j),
    fun _ _ j => v.lower_energy y (y.lower_score j)⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
