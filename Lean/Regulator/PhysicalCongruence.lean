import SlicePullback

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

namespace Moving
variable (i j k : Slot l M)

variable (y v : Space2 l M)

lemma pairing_sum : inner ℝ y v = ∑ j : Slot l M, v j.1 j.2 * y j.1 j.2 := by
  have g : (∑ c, ∑ j, v j c • pulse j c : Space2 l M) = v :=
    superpose (fun j => v j.1 j.2)
  conv_lhs => rw [← g]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [inner_sum,real_inner_smul_right]
  exact sum_congr rfl fun c _ => sum_congr rfl fun j _ => by rw [test_axis y (c,j)]

lemma congruent {T K S : Op l M}
    (e : ∀ v w, inner ℝ (T v) w = inner ℝ (K (S v)) (S w)) :
    mat T = (mat S)ᵀ * mat K * mat S := by
  rw [Matrix.mul_assoc,← product]
  ext i j : 2
  simp only [mat,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,LinearMap.comp_apply]
  rw [← test_axis,e,pairing_sum,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]

def frameAt (t : ℝ) (u : AngleSlot M → ℝ) := frame (selected B (atField t u))

include old in
theorem left_germ (t : ℝ) {S : SeriesMat l M} (w : Represents B H t S) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u, ∀ W : Form (leftAction B (atField t u)),
      mat W.op = (mat (frameAt B t u))ᵀ *
        (mat H.op * (1-Jacobian.read (unitPoint u hu) S)) * mat (frameAt B t u) := by
  filter_upwards [congruence B old t,w] with u e p
  intro hu W
  rw [(p hu).1]
  exact congruent (e W)

lemma frame_coefficient :
    frame y (pulse j.1 j.2) i.1 i.2 =
      if i.1 = j.1 then RawFrame.B (y i.1) i.2 j.2 else 0 := by
  rw [frame_entry i]
  by_cases e : i.1 = j.1
  · rw [if_pos e]
    have b : pulse j.1 j.2 i.1 = unitAxis j.2 := by simp [pulse,e]
    rw [b,Matrix.mulVec,dotProduct,sum_eq_single j.2]
    · simp [unitAxis]
    · intro k _ a; simp [unitAxis,a]
    simp
  rw [if_neg e]
  simp [pulse,e]

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
