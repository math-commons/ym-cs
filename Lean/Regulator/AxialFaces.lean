import AxialIteration


open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Axial

variable (x : Site (fine l M)) (i j : Axis) (n : ℕ)
variable (A S : Links (fine l M) (Row M)) (p : Site (fine l M) → Row M)
variable {b₁ : ℝ} {U : Finset Axis}

lemma entry (y : Site M) (k : Axis) :
    mass l r (start l y) (Pi.single ((y,i),k) 1) = 1 := by
  rw [mass,sum_eq_single ((y,i),k)]
  · simp [rawMark,Slice.corner]
  · intro v _ e
    simp [e]
  simp

include hr in
lemma neighbor (y : Site M) (k : Axis) :
    mass l r (start l y) (Pi.single ((y+d M j,i),k) 1) ≤ Real.exp r := by
  have h := axis_dist (start l y) j l.val le_rfl
  rw [go,← aligned] at h
  exact (shift hr _ _ _ h).trans_eq (by rw [entry,mul_one,mul_one])

include hr in
lemma four (l : ℕ+) (f : Face M) :
    mass l r (start l (feet f)) (incidence f) ≤ faceStart r := by
  obtain ⟨⟨⟨y,i⟩,k⟩,j⟩ := f
  simp only [incidence,diff,curl,feet,AnalyticHistory.tail,AnalyticHistory.axis,AnalyticHistory.color]
  refine (mass_minus _ _ _ _ _).trans ((add_le_add (mass_minus _ _ _ _ _) le_rfl).trans
    ((add_le_add (add_le_add (plus _ _ _) le_rfl) le_rfl).trans ?_))
  rw [entry,entry]
  unfold faceStart
  linarith only [neighbor (l := l) hr i j y k,neighbor (l := l) hr j i y k,Real.one_le_exp hr]

include hr in
lemma pushed (f : Face M) (a : ℝ) :
    mass l r x (a • incidence f) ≤ |a| * Powers.penalty r l x (feet f) * faceStart r := by
  have eq : mass l r x (a • incidence f) = |a| * mass l r x (incidence f) := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have m := shift hr x (start l (feet f)) (incidence f) le_rfl
  refine m.trans ?_
  unfold Powers.penalty Powers.unitAt scaledSite
  rw [YMCS.Ward.Path.scaled (by positivity),YMCS.Ward.Path.scaled (by positivity),one_div]
  exact mul_le_mul_of_nonneg_left (four hr l f) (by positivity)

lemma mass_sum {ι : Type} [Fintype ι] (v : ι → Row M) :
    mass l r x (∑ i, v i) ≤ ∑ i, mass l r x (v i) := by
  simp only [mass,Finset.sum_apply]
  rw [sum_comm (s := (univ : Finset ι))]
  exact sum_le_sum fun j _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

def fieldAt (k : Axis) : Links (fine l M) (Row M) := fun x i => unrotated B ((x,i),k)

include hr in
lemma bend (e : Extension B r D) (k : Axis) :
    Bends (fieldAt B k) r (D * YMCS.Ward.Path.ratio l * YMCS.Ward.Path.ratio l * faceStart r) := by
  intro x i j
  obtain ⟨a,u,b⟩ := e (((x,i),k),j)
  change mass l r x (diff (unrotated B) (((x,i),k),j)) ≤ _
  rw [u]
  refine (mass_sum _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right b
    (by unfold faceStart; positivity)))
  rw [carries,sum_mul]
  exact sum_le_sum fun v _ => pushed hr x v _

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
