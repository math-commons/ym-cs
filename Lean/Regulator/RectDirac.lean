import RectFree
import TiltPowers
import RectParam
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.SignedCover.TiltDisk
variable (a : Rect M N)

variable {X₀ : Type} [TopologicalSpace X₀] {U₁ : X₀ → Field M}

/-- A single phase over the entire patch. Both free coefficients
are independent of the background field. -/
theorem Rect.dirac_cost (h : Tall m M) (u : 4 ≤ m) (p : Close width (1:Field M))
    (c : Continuous U₁) (small : ∀ i, Close width (U₁ i)) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ YMCS.SignedCover.TiltDisk.Lifted ξ (2*tailCost N m)
      (fun i => (dirac (U₁ i)).det ^ a.degree)
      (fun i => (dirac (a.copy (U₁ i))).det) := by
  have q : Close width (1:Field N) := fun i => p (a.project i.1,i.2)
  obtain ⟨ξ,y,r⟩ := strip (X := X₀) (ε := tailCost N m)
    (pow_ne_zero a.degree (free_ne p)) (free_ne q) (a.free_cost h u p)
  refine ⟨ξ,y,?_⟩
  rw [two_mul]
  apply r
  simpa only [mixed_value,mul_pow] using a.log_family h u c small

def detCost (k : ℤ) (M : Shape) (m : ℕ) := (k.natAbs:ℝ) * (2*tailCost M m)

theorem Rect.wilson_cost (h : Tall m M) (u : 4 ≤ m) (p : Close width (1:Field M))
    (k : ℤ) (c : Continuous U₁) (small : ∀ i, Close width (U₁ i)) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ YMCS.SignedCover.TiltDisk.Lifted ξ (detCost k N m)
      (fun i => determinant k (U₁ i)^a.degree)
      (fun i => determinant k (a.copy (U₁ i))) := by
  obtain ⟨ξ,y,r⟩ := a.dirac_cost h u p c small
  by_cases g : k < 0
  · refine ⟨(star ξ)^k.natAbs,by rw [norm_pow,norm_star,y,one_pow],?_⟩
    have t := r.conjugate.power k.natAbs
    simp only [star_pow] at t
    simp only [determinant,if_pos g,← pow_mul]
    rw [Nat.mul_comm]
    simpa only [detCost,← pow_mul] using t
  refine ⟨ξ^k.natAbs,by rw [norm_pow,y,one_pow],?_⟩
  simp only [determinant,if_neg g,← pow_mul]
  rw [Nat.mul_comm]
  simpa only [detCost,← pow_mul] using r.power k.natAbs

end Repeated

end
end YMCS.Torus.Vacuum.Forest
