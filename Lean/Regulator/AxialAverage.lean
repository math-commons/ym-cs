import AxialError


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

lemma avg_add : avg x j (A+S) = avg x j A + avg x j S := by
  simp only [avg,part,Pi.add_apply,sum_add_distrib,smul_add]

lemma avg_interp (e : i ≠ j) :
    avg x j (interp i A) =
      (1-frac x i) • avg (floorAt l x i) j A +
      frac x i • avg (go (floorAt l x i) i l.val) j A := by
  have shift (k) : go (go (floorAt l x i) j k) i l.val =
      go (go (floorAt l x i) i l.val) j k := by rw [go,go,go,go,add_right_comm]
  simp only [avg,part,interp,if_neg (Ne.symm e),transverse x i j _ e,shift,frac,
    off x j i _ e,sum_add_distrib,← smul_sum,smul_add]
  rw [smul_comm (l.val:ℝ)⁻¹ (1-_),smul_comm (l.val:ℝ)⁻¹ (_*_ : ℝ)]

def alignedOn (U : Finset Axis) (x : Site (fine l M)) :=
  ∀ i, i ∉ U → pos l x i = 0

lemma below (e : alignedOn (insert i U) x) : alignedOn U (floorAt l x i) := by
  intro j a
  by_cases g : j = i
  · subst j
    exact lower x i
  rw [other x i j g]
  exact e j (by simp [g,a])

lemma above (e : alignedOn (insert i U) x) :
    alignedOn U (go (floorAt l x i) i l.val) := by
  intro j a
  by_cases g : j = i
  · subst j
    exact upper x i
  rw [off _ i j _ g]
  exact below x i e j a

def Ready (U : Finset Axis) (A : Links (fine l M) (Row M)) (r c : ℝ) :=
  ∀ x, alignedOn U x → ∀ j,
    (j ∈ U → mass l r x (A x j) ≤ c) ∧
    (j ∉ U → mass l r x (avg x j A) ≤ c)

include hr in
lemma interpolate_bound (outside : i ∉ U) (f : Ready U A r c) (e : alignedOn (insert i U) x) :
    (j ∈ insert i U → mass l r x (interp i A x j) ≤ Real.exp (r*2)*c) ∧
    (j ∉ insert i U → mass l r x (avg x j (interp i A)) ≤ Real.exp (r*2)*c) := by
  have k := f _ (below x i e)
  have z := f _ (above x i e)
  have m (v : Row M) (a : mass l r (floorAt l x i) v ≤ c) :
      mass l r x v ≤ Real.exp (r*2)*c := by
    apply moved hr x i v (show 0 ≤ l.val from Nat.zero_le _)
    simpa [go] using a
  obtain ⟨a,b⟩ := frac_bounds x i
  constructor
  · intro h
    by_cases u : j = i
    · subst j
      simp only [interp,if_true]
      exact m _ ((k i).2 outside)
    have t : j ∈ U := (mem_insert.mp h).resolve_left u
    simp only [interp,if_neg u]
    exact mixed _ _ _ a b (m _ ((k j).1 t)) (moved hr x i _ le_rfl ((z j).1 t))
  intro h
  have u : j ≠ i := fun t => h (mem_insert.mpr (.inl t))
  have t : j ∉ U := fun t => h (mem_insert.mpr (.inr t))
  rw [avg_interp _ _ _ _ (Ne.symm u)]
  exact mixed _ _ _ a b (m _ ((k j).2 t)) (moved hr x i _ le_rfl ((z j).2 t))

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
