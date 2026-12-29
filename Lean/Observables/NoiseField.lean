import NoiseRows

/-!
# The correction in the one-mark integral for the original SU(2) regulator
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Angular Real
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos
open YMCS.Torus.Vacuum.Slice (cont_factor)
variable {M : Shape} {s b c d R C : ℝ}
variable {f g : Field M → ℂ}
variable {T : Finset (Site M × Axis)}

open YMCS.Torus.Cells YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.MeanSeries YMCS.AbsoluteComposition
open YMCS.SpatialCost YMCS.RowSubstitution
variable {J Γ Λ : Type} [AddCommMonoid J] {l : ℕ+} {ρ r : ℝ}

open YMCS.Torus.Vacuum.Slice (Scaled scaledSite unit_step)
variable {x : Site M}


variable {n : ℕ} {A : Locations n} {P : Fin n → Label} {F τ : ℝ}

lemma LinkPoly.bound (p : LinkPoly T 1 b f) (U : Field M) : ‖f U‖ ≤ b := by
  induction p with
  | constant => exact le_rfl
  | add _ _ a b => exact (norm_add_le ..).trans (add_le_add a b)
  | @link e t i j _ _ _ y =>
    rw [norm_mul,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (entry_le (U e).property i j)).trans y
  | lift _ h a => exact a.trans h

lemma clover_uniform : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s →
    ∀ (M : Shape) (x : Site M) (p : Label) (V : Field M), ‖correction s x p V‖ ≤ C/s := by
  obtain ⟨C,v,h⟩ := clover_noise
  refine ⟨C,v,fun s t M x p V => ?_⟩
  simpa only [one_pow,mul_one,correction] using (h s t 1 zero_le_one M x p).bound V

lemma averaged_covariant (s : ℝ) (f : Field M → ℂ) (c : Continuous f)
    (h : ∀ g U, f (Torus.rotate g U) = f U) (g : Frames (Cells.fine l M))
    (U : Field (Cells.fine l M)) :
    averaged s f (Vacuum.predict l M (Torus.rotate g U)) = averaged s f (Vacuum.predict l M U) := by
  rw [noise_eval s c,noise_eval s c]
  let k := fun V : Field M => Slice.kernel l M s (Torus.rotate g U) V • f V
  have m : Measurable k :=
    ((Slice.meas_kernel l M s).comp (measurable_const.prodMk measurable_id)).smul c.measurable
  rw [Slice.change_variables (Slice.cornersOf l M g) m]
  apply integral_congr_ae
  filter_upwards with V
  simp only [k,Slice.kernel_covariant,h]

lemma marked_correction (F τ : ℝ) (A : Locations n) (P : Fin n → Label) (i : Fin n)
    (U : Field (Cells.fine l M)) :
    coarseInput l τ M A P F i U = price F *
      (fieldAt M A P i (Vacuum.predict l M U) +
        correction (max (F/τ) 0) (address M A i) (P i) (Vacuum.predict l M U)) := by
  unfold coarseInput smoothed correction fieldAt address
  unfold Shell.LocalPhase.baseY
  rw [add_comm,sub_add_cancel]

lemma marked_covariant (F τ : ℝ) (A : Locations n) (P : Fin n → Label) (i : Fin n)
    (g : Frames (Cells.fine l M)) (U : Field (Cells.fine l M)) :
    coarseInput l τ M A P F i (Torus.rotate g U) = coarseInput l τ M A P F i U := by
  unfold coarseInput smoothed
  rw [averaged_covariant _ (fieldAt M A P i) (Y_continuous 1 _ _)
    (fun g U => Y_rotated ..) g U]

lemma insertion_covariant (F τ : ℝ) (A : Locations n) (P : Fin n → Label) (i j : Fin n)
    (g : Frames (Cells.fine l M)) (U : Field (Cells.fine l M)) :
    insertion l τ M A P F i j (Torus.rotate g U) = insertion l τ M A P F i j U := by
  have a : fineInput l M A P F j (Torus.rotate g U) = fineInput l M A P F j U := by
    unfold fineInput fieldAt Shell.LocalPhase.baseY
    rw [Y_rotated]
  simp only [insertion,switched,a,marked_covariant]

#print axioms LinkPoly.bound
#print axioms clover_uniform
#print axioms averaged_covariant
#print axioms marked_correction
#print axioms marked_covariant
#print axioms insertion_covariant

end YMCS.Marked.XJ.Match.Compatible
