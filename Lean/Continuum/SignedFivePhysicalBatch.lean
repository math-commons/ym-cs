import SignedFiveFineWord
/-! Full physical error for a signed product with at least one outgoing alarm. -/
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

lemma Batch.physical (b : Batch l τ k n m (j+4*n) q M)
    (w : Wide (Cells.fine l M)) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site (Cells.fine l M)) (u : ∀ i, ‖d i‖ ≤ beta 1 q.a)
    (h : ∀ i, Facial (y i) (P i)) (i : Fin m)
    (g : Forces (y i) (MarkFlow.radius (cooling l q)) (P i)) :
    ‖outgoing (beta 1 q.a) k (cooling l q/τ) (testProduct P) (physicalWord q d a z)‖ ≤
      8^n*q.a^(j+1) := by
  have t := beta_pos q
  have e := b (fun r => cloverTest (beta 1 q.a) (d r) (a r) (z r))
    (fun r => anchor (reachFace l) (z r))
    (fun r => clover_in_patch w _ _ t (u r) _) P y h i g
  have f : 0 < 2*beta 1 q.a := by positivity
  rw [normalized_word,outgoing_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg f.le,
    div_le_iff₀ (pow_pos f n)] at e
  unfold physicalWord
  rw [outgoing_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  exact (div_le_div_of_nonneg_right e (pow_pos q.pos _).le).trans_eq (scale_cost q n j)

abbrev Faces (M : Shape) := Site M × Axis

def alarms (t : ℝ) (e : Fin m → Faces M) := testProduct (fun i => Forest.badFace t (e i))

lemma Batch.named (b : Batch l τ k n m (j+4*n) q M) (r : 0 < m)
    (w : Wide (Cells.fine l M)) (d : Fin n → ℂ) (a : Fin n → Label)
    (z : Fin n → Site (Cells.fine l M)) (u : ∀ i, ‖d i‖ ≤ beta 1 q.a)
    (e : Fin m → Faces M) :
    ‖outgoing (beta 1 q.a) k (cooling l q/τ) (alarms (MarkFlow.radius (cooling l q)) e)
      (physicalWord q d a z)‖ ≤ 8^n*q.a^(j+1) := by
  let i : Fin m := ⟨0,r⟩
  exact b.physical w d a z u (y:=fun j => (e j).1)
    (fun j => (face_alarm _ (e j).2 _).1) i (face_alarm _ (e i).2 _).2

end YMCS.Marked.Shell.LocalPhase
end
