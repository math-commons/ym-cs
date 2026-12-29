import ClassicalCosts

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

variable {F : Space2 l M → ℝ} (W : Form F)
variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)}
    (b : Controls m H W) (a : Reach (anchor l M) W.op 26) (c : Small s.η U)
variable {V : Field M} {η z : ℝ} (g : ChartSize s.ρ η) (e : Small η V)
  (p : 0 ≤ z) (k : z ≤ s.limit)

abbrev Origin (l : ℕ+) (M : Shape) := Site (fine l M) ⊕ Site M

def whereAt (l : ℕ+) (M : Shape) : Origin l M → Site (fine l M) :=
  Sum.elim id (start l)

def classPrice (s : Scale l m H) (τ : ℝ) :=
  max (l.val * (3 * onFaces s)) (|τ⁻¹| * (3 * onMismatch s))

structure Expansion (s : Scale l m H) (W : Form F) (τ z : ℝ)
    (V : Field M) (U : Field (fine l M)) (L : Origin l M → HighSeries l M) : Prop where
  price : ∀ x, BoundAt s (whereAt l M x) (L x) (classPrice s τ)
  exact_value : ∀ (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1),
    ∑ x, evaluate (unitPoint u h) (L x) =
      ↑(bare l M τ energy V U (offset W (s.σ*z) (wave u)))

include b a c g e p k in
theorem classical_expansion (τ : ℝ) :
    ∃ L, Expansion s W τ z V U L := by
  obtain ⟨D,d,q⟩ := actual_faces W s b a c g e p k
  obtain ⟨E,r,t⟩ := actual_mismatch W s b a c g e p k
  refine ⟨Sum.elim (fun x => (l.val:ℝ) • ∑ i, D x i) (fun x => τ⁻¹ • ∑ i, E x i),?_,?_⟩
  · rintro (x|x)
    · simp only [BoundAt,Sum.elim_inl,whereAt,id,scaleCost,abs_of_nonneg (Nat.cast_nonneg l.val : (0:ℝ) ≤ _)]
      refine le_trans ?_ (le_max_left _ _)
      refine mul_le_mul_of_nonneg_left ((sumCost _ _ _).trans ?_) (by positivity)
      simpa [Axis] using (sum_le_sum (s := univ) (fun i _ => d x i) :
        ∑ i, cost _ (D x i) ≤ ∑ _ : Axis, onFaces s)
    · simp only [BoundAt,Sum.elim_inr,whereAt,scaleCost]
      refine le_trans ?_ (le_max_right _ _)
      refine mul_le_mul_of_nonneg_left ((sumCost _ _ _).trans ?_) (abs_nonneg _)
      simpa [Axis] using (sum_le_sum (s := univ) (fun i _ => r x i) :
        ∑ i, cost _ (E x i) ≤ ∑ _ : Axis, onMismatch s)
  · intro u hu
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,map_smul,map_sum,q u hu,t u hu,Complex.real_smul,
      ← mul_sum]
    change _ = Complex.ofReal ((l.val:ℝ) * energy (shifted W U (s.σ*z) u) +
      distance l M (shifted W U (s.σ*z) u) V / τ)
    rw [distance,Finset.sum_comm (f := fun i x => defect (lag l M (shifted W U (s.σ*z) u) V (x,i))),div_eq_inv_mul]
    simp only [Complex.ofReal_add,Complex.ofReal_mul,energy,Complex.ofReal_sum,defect]


end
end YMCS.Torus.Vacuum.Slice
