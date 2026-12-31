import JetRelayStep
/-!
# A common error budget for all initial segments of the history
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open YMCS.Curvature.Scales

def prefixSet (n m : ℕ) := univ.filter fun i : Fin n => i.val < m

variable {n m : ℕ}

lemma in_prefix (i : Fin n) : i ∈ prefixSet n m ↔ i.val < m := by
  simp [prefixSet]

theorem telescope {G : Type} [AddCommGroup G] (hm : m ≤ n) (f : ℕ → G) :
    (∑ i ∈ prefixSet n m, (f (i.val+1) - f i.val)) = f m - f 0 := by
  rw [← Finset.sum_range_sub f m]
  symm
  refine Finset.sum_bij (fun i a => ⟨i,(Finset.mem_range.mp a).trans_le hm⟩) ?_ ?_ ?_ ?_
  · exact fun _ a => (in_prefix _).mpr (Finset.mem_range.mp a)
  · exact fun _ _ _ _ e => congrArg Fin.val e
  · exact fun i a => ⟨i.val,Finset.mem_range.mpr ((in_prefix i).mp a),rfl⟩
  exact fun _ _ => rfl

theorem partial_error (hm : m ≤ n) (f : ℕ → ℂ) (u : Fin n → ℂ)
    (charge : Fin n → ℝ) (b : ℝ) (hb : (∑ i, charge i) ≤ b)
    (nn : ∀ i, 0 ≤ charge i)
    (e : ∀ i : Fin n, i.val < m → ‖f (i.val+1) - f i.val - u i‖ ≤ charge i) :
    ‖f m - f 0 - ∑ i ∈ prefixSet n m, u i‖ ≤ b := by
  rw [← telescope hm f,← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i h => e i ((in_prefix i).mp h)).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)).trans hb))

#print axioms telescope
#print axioms partial_error
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
