import SignedFiveJointComplex
/-! Restore physical powers for the joint core. -/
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


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

variable {A : Fin n → Field (Cells.fine o M) → ℂ} {z₀ : Fin n → Site (Cells.fine o M)}

lemma loss_div (β : ℝ) (k : ℤ) (D : Cut o M) {s : ℝ} (p : 0 ≤ s)
    (J : Field (Cells.fine o M) → ℂ) (z : ℂ) :
    cutLoss β k D p (fun U => J U / z) = cutLoss β k D p J / z := by
  unfold cutLoss
  rw [← expect_div]
  simp only [div_mul_eq_mul_div]

lemma JointComplex.physical (b : JointComplex k o τ q M n (j+4*n))
    (w : Wide (Cells.fine o M)) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site (Cells.fine o M)) (u : ∀ i, ‖d i‖ ≤ beta 1 q.a)
    (p : 0 ≤ cooling o q/τ) :
    ‖cutLoss (beta 1 q.a) k (coreCut o M (cooling o q)) p (physicalWord q d a z)‖ ≤
      8^n*q.a^(j+1) := by
  have t := beta_pos q
  have e := b p (fun r => cloverTest (beta 1 q.a) (d r) (a r) (z r))
    (fun r => anchor (reachFace o) (z r))
    (fun r => clover_in_patch w _ _ t (u r) _)
  have f : 0 < 2*beta 1 q.a := by positivity
  rw [normalized_word,loss_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg f.le,
    div_le_iff₀ (pow_pos f n)] at e
  unfold physicalWord
  rw [loss_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  exact (div_le_div_of_nonneg_right e (pow_pos q.pos _).le).trans_eq (scale_cost q n j)



end YMCS.Marked.Shell.LocalPhase
end
