import RectDirac
import RectNext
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

lemma Rect.gauge (U : Field M) (β : ℝ) :
    (Torus.gauge β U)^a.degree = Torus.gauge β (a.copy U) := by
  rw [Torus.gauge,Torus.gauge,← Real.exp_nat_mul,a.energy]
  congr 1
  ring

lemma detCost_nn : 0 ≤ detCost k N m :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) tailCost_nn)

lemma detCost_value (k : ℤ) (N : Shape) (m : ℕ) :
    2*detCost k N m = 4*bill k*count N*exp (-(decayRate*m)) := by
  unfold detCost bill tailCost
  rw [neg_mul]
  ring

variable {X₀ : Type} [TopologicalSpace X₀] {U₁ : X₀ → Field M}

theorem Rect.bare_track (h : Tall m M) (u : 4 ≤ m) (p : Close width (1:Field M))
    (k : ℤ) (β : ℝ) (j : LawIndex) (c : Continuous U₁) (small : ∀ i, Close width (U₁ i)) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ YMCS.SignedCover.TiltDisk.Lifted ξ (2*detCost k N m)
      (fun i => component (Laws.start M β k) j (U₁ i)^a.degree)
      (fun i => component (Laws.start N β k) j (a.copy (U₁ i))) := by
  obtain ⟨ξ,y,q⟩ := a.wilson_cost h u p k c small
  have nh : 0 ≤ detCost k N m := detCost_nn
  cases j with
  | signed =>
    refine ⟨ξ,y,?_⟩
    change YMCS.SignedCover.TiltDisk.Lifted ξ (2*detCost k N m) (fun i => (density β k (U₁ i))^a.degree)
      (fun i => density β k (a.copy (U₁ i)))
    simp only [density,mul_pow,← Complex.ofReal_pow,a.gauge]
    exact (q.raise (by linarith)).scaled _
  | empty =>
    refine ⟨1,norm_one,fun _ => 0,continuous_const,fun i => ?_⟩
    change ‖(0:ℂ)‖ ≤ _ ∧ (Torus.gauge β (U₁ i):ℂ)^a.degree = (Torus.gauge β (a.copy (U₁ i)):ℂ)*1*Complex.exp 0
    rw [← Complex.ofReal_pow,a.gauge]
    exact ⟨by rw [norm_zero]; linarith,by rw [Complex.exp_zero,mul_one,mul_one]⟩
  | paired =>
    refine ⟨1,norm_one,?_⟩
    change YMCS.SignedCover.TiltDisk.Lifted 1 (2*detCost k N m) (fun i => (Torus.paired β k (U₁ i):ℂ)^a.degree)
      (fun i => (Torus.paired β k (a.copy (U₁ i)):ℂ))
    have w := q.paired y
    simp only [norm_pow,← pow_mul] at w
    simp only [Torus.paired,← Complex.ofReal_pow,mul_pow,a.gauge,Complex.ofReal_mul,← pow_mul]
    rw [Nat.mul_comm 2]
    exact w.scaled _

end Repeated

end
end YMCS.Torus.Vacuum.Forest
