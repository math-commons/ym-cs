import ColourProbes

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
namespace ResponseKernel
open Schur.Window
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (old : Solved τ (fine l M) β C A)
    (W : Form (bare l M τ (normalizedAction β A) 1 1))

include old in
lemma far_pair {x y : Space2 l M} (a : Apart (anchor l M) 26 x y) :
    2 * inner ℝ (W.op x) y =
    l.val / β * (incoming β C (x+y) - incoming β C x - incoming β C y) := by
  obtain ⟨_,t,_,_⟩ := data old
  obtain ⟨_,_,z,w⟩ := tower_properties t
  have b (v : Space2 l M) := w _ _ (displaced_jet v)
  have q := (((b (x+y)).sub (b x)).sub (b y)).const_mul (l.val / β)
  have p := ((W.second (x+y)).sub (W.second x)).sub (W.second y)
  rw [HighForm.expand W.symm] at p
  have P := tendsto_nhds_unique p (q.congr' (Eventually.of_forall (fun c => ?_)))
  · unfold incoming
    linarith
  have d : Apart (anchor l M) 26 (c • x) (c • y) := by
    intro i j h
    rcases a i j h with g | g
    · left; rw [PiLp.smul_apply,g,smul_zero]
    · right; rw [PiLp.smul_apply,g,smul_zero]
  have e := local_distance l M 1 1 _ _ d
  simp only [bare,normalizedAction,smul_add]
  simp only [show (0:Space2 l M).ofLp = 0 from rfl,still,z,div_eq_mul_inv] at e ⊢
  linear_combination -(2*(c^2)⁻¹*τ⁻¹) * e

end ResponseKernel
end
end YMCS.Torus.Vacuum.Slice
