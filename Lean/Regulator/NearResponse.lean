import DerivativeRows

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)

variable (W : Form (bare l M τ (normalizedAction β A) 1 1))

variable {m K α : ℝ} (d : Decay m K α) (u : LocalForce B W m K)
open Real


lemma row_continuous (j : Free l M) (r : ℝ) :
    Continuous (fun D : Space M →L[ℝ] Space2 l M => derivativeRow D r j) := by
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro c _
  have h : Continuous (fun D : Space M →L[ℝ] Space2 l M => D (probe x i c)) :=
    continuous_id.clm_apply continuous_const
  exact continuous_const.mul (((PiLp.continuous_apply 2
    (fun _ : Free l M => Colour.Triple) j).comp h).norm)

def NearRows (B : Branch l M β τ A) (r C : ℝ) : Prop :=
  ∀ᶠ v in 𝓝 (0 : Space M),
    rawPoint (selected B v) = B.center (lift v) ∧
      ContDiffAt ℝ ω (selected B) v ∧
      (∀ j, derivativeRow (fderiv ℝ (selected B) v) r j ≤ C)

include d u ht in
theorem near_rows (a : Reach (anchor l M) W.op 26) :
    NearRows B (α/2) (stationaryPrice l τ m K α + 1) := by
  have smooth := u.derivative
  have c : ContinuousAt (fderiv ℝ (selected B)) 0 :=
    (smooth.fderiv_right (m := ω) (by simp)).continuousAt
  have h (j : Free l M) : ∀ᶠ v in 𝓝 (0:Space M),
      derivativeRow (fderiv ℝ (selected B) v) (α/2) j ≤ stationaryPrice l τ m K α + 1 := by
    have x := (row_continuous j (α/2)).continuousAt.comp (x := (0:Space M)) c
    have q : derivativeRow (response B) (α/2) j < stationaryPrice l τ m K α + 1 :=
      (stationary_rows B ht W d u a j).trans_lt (lt_add_one _)
    exact (x.tendsto.eventually (gt_mem_nhds q)).mono fun _ e => le_of_lt e
  exact (selected_point B).and ((smooth.eventually (by simp)).and (eventually_all.mpr h))

/-- The rate and the price come before the torus size. The
neighborhood for the actual derivative can shrink with the torus. -/
theorem wilson_derivative (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ r C : ℝ, 0 < r ∧
      ∀ (M : Shape) (β : ℝ), 0 < β → ∀ B : Branch l M β τ (fun U => β * energy U),
        NearRows B r C := by
  obtain ⟨m,K,α,d,h⟩ := uniform_force l ht
  refine ⟨α/2,stationaryPrice l τ m K α + 1,half_pos d.e,?_⟩
  intro M β p B
  obtain ⟨W,w⟩ := h (.start _ p) B
  exact near_rows B ht W d w (initial_range p W)


end
end YMCS.Torus.Vacuum.Slice
