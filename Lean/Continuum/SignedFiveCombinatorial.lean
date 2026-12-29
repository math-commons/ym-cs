import SignedFiveMarkWeight
/-! Pay for every ordered tuple of faces before summing, including repeated indices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

lemma price_count {C a : ℝ} (y : 0 ≤ a) (D : ℕ)
    (u : (D:ℝ)*a^3 ≤ C) (n m j : ℕ) :
    (D:ℝ)^m * (8^n*a^(j+3*m+1)) ≤ C^m*8^n*a^(j+1) := by
  rw [show j+3*m+1=j+1+3*m by omega,pow_add _ (j+1),pow_mul]
  have h := pow_le_pow_left₀ (by positivity) u m
  rw [mul_pow] at h
  refine (le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (by positivity : (0:ℝ) ≤ 8^n)) (pow_nonneg y (j+1)))
  ring

def countPower (q : Mesh 1) (l : ℕ+) (m : ℕ) (V : Field M) :=
  failures (MarkFlow.radius (cooling l q)) V ^ m

lemma Batch.moment (b : Batch l τ k n m (j+3*m+4*n) q M) (r : 0 < m)
    (w : Wide (Cells.fine l M)) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site (Cells.fine l M)) (u : ∀ i, ‖d i‖ ≤ beta 1 q.a)
    (p : 0 < τ) {C : ℝ} (y : Fintype.card (Faces M)*q.a^3 ≤ C) :
    ‖tallyAt l τ k q d a z (countPower q l m)‖ ≤ C^m*8^n*q.a^(j+1) := by
  unfold tallyAt countPower
  rw [tally_power (sent_int p _ _ _ _ _),Finset.sum_div]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ =>
    b.named r w d a z u e).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact price_count q.pos.le _ y _ _ _

end YMCS.Marked.Shell.LocalPhase
end
