import DualPower

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

def combined (z : Slot l M → ℝ) (u : J → ℂ) :=
  Sum.elim (fun i => (z i:ℂ)) u

lemma joint_unit {z : Slot l M → ℝ} {u : J → ℂ} (hz : ∀ i, |z i| ≤ 1)
    (hu : ∀ j, ‖u j‖ ≤ 1) (i) : ‖combined z u i‖ ≤ 1 := by
  cases i with
  | inl x => simpa [combined] using hz x
  | inr x => exact hu x

def addend (t : ℝ) (f : Slot l M ⊕ J → ℂ) (d : RootIndex l M × Key l M J) :=
  (↑(t^surplus d.1):ℂ)⁻¹ * (Occurrence.power f d.2 * entry d.2 (G d.1))

def exponentAt (t : ℝ) (f : Slot l M ⊕ J → ℂ) (h : ∀ i, ‖f i‖ ≤ 1) :=
  ∑ i, (↑(t^surplus i):ℂ)⁻¹ * evaluate (character f h) (G i)

theorem exp_sum {f : Slot l M ⊕ J → ℂ} (h : ∀ i, ‖f i‖ ≤ 1) (t : ℝ) :
    HasSum (addend G t f) (exponentAt G t f h) := by
  have b (i : RootIndex l M) :=
    ((Evaluation.converges (character f h) (G i)).hasSum.mul_left (↑(t^surplus i):ℂ)⁻¹)
  have a : Summable (addend G t f) := by
    apply Summable.of_norm
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨fun i => (b i).summable.norm,(hasSum_fintype _).summable⟩
  refine (show ∑' p, addend G t f p = exponentAt G t f h from ?_) ▸ a.hasSum
  rw [a.tsum_prod,tsum_fintype]
  exact sum_congr rfl fun i _ => (b i).tsum_eq

theorem exp_labels (b : Anchors s q C G) {f : Slot l M ⊕ J → ℂ}
    (h : ∀ i, ‖f i‖ ≤ 1) (t : ℝ) :
    HasSum (fun k : Letter l M J => addend G t f k.val) (exponentAt G t f h) := by
  refine (hasSum_subtype_iff_of_support_subset ?_).mpr (exp_sum G h t)
  intro d hd
  by_contra e
  change ¬surplus d.1 < deg (high d.2) at e
  exact hd (by simp [addend,b.starts d.1 d.2 (not_lt.mp e)])

end
end YMCS.Torus.Vacuum.Slice.TwoFields
