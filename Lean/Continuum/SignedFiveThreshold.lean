import SignedFiveMatched
/-! Normalize the marked test by a fixed polynomial in inverse spacing. -/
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

lemma outgoing_div (β : ℝ) (k : ℤ) (s : ℝ) (f : Comparison.Test M)
    (J : Field (Cells.fine l M) → ℂ) (z : ℂ) :
    outgoing β k s f (fun U => J U / z) = outgoing β k s f J / z := by
  simp only [outgoing,Cut.applyK,Complex.real_smul,← mul_div_assoc,integral_div]
  rw [div_right_comm]

lemma clover_max (p : 0 < β) (y : Site N) (a : Label) {c : ℂ} (b : ‖c‖ ≤ β)
    (U : Field N) : ‖(Y β U y a - c)/((2*β:ℝ):ℂ)‖ ≤ 1 := by
  have d : 0 < 2*β := by positivity
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg d.le,div_le_one d]
  exact (norm_sub_le _ _).trans (by linarith [Y_bound p.le U y a])

lemma RoomAt.shifted_mark {z y : Site N} (h : RoomAt z R 3 y) (b : Wide N) (g : 0 < β)
    (p : Label) {c : ℂ} (e : ‖c‖ ≤ β) :
    Box (2*R+1) (fun U => (Y β (slide z U) y p-c)/((2*β:ℝ):ℂ)) := by
  refine ⟨((((Y_continuous β y p).measurable.comp (slide_law z).measurable).sub
    measurable_const).div_const _),fun U => clover_max g y p e _,?_⟩
  intro U V a
  have q := (h.mark b g p).localize _ _ a
  have j : (β:ℂ) ≠ 0 := by exact_mod_cast g.ne'
  rw [(div_left_inj' j).mp q]

end YMCS.Marked.Shell.LocalPhase
end
