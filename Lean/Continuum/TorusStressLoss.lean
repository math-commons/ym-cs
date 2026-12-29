import TorusStressChoice
/-! The loss compares two secants at equal spans with a separate lattice reading and penalizes long spans. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}

def span (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)

lemma span_pos (n : ℕ) : 0 < span n := by unfold span; positivity

lemma span_lt (n : ℕ) : span n < 1 := by
  rw [span,div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma span_small : Tendsto span atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop)

def loss (f : ℝ → ℝ) (z : ℝ) (n : ℕ) :=
  span n + |chord f (1-span n) - z| + |chord f (1+span n) - z|

lemma loss_pos (f : ℝ → ℝ) (z : ℝ) (n : ℕ) : 0 < loss f z n := by
  have := span_pos n
  unfold loss
  positivity

lemma chord_deriv (d : HasDerivAt f z 1) :
    Tendsto (chord f) (𝓝[≠] 1) (𝓝 z) :=
  (hasDerivAt_iff_tendsto_slope.mp d).congr fun u => slope_def_field f 1 u

lemma ends_limit :
    Tendsto (fun n => 1-span n) atTop (𝓝[≠] 1) ∧
    Tendsto (fun n => 1+span n) atTop (𝓝[≠] 1) := by
  constructor
  · exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using span_small.const_sub 1,
      .of_forall fun n => (sub_lt_self _ (span_pos n)).ne⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using span_small.const_add 1,
    .of_forall fun n => (lt_add_of_pos_right _ (span_pos n)).ne'⟩

lemma loss_limit (d : HasDerivAt f z 1) : Tendsto (loss f z) atTop (𝓝 0) := by
  have p := chord_deriv d
  unfold loss
  simpa only [sub_self,abs_zero,add_zero,Function.comp_def] using
    (span_small.add (((p.comp ends_limit.1).sub_const z).abs)).add
      (((p.comp ends_limit.2).sub_const z).abs)

end YMCS.Marked.Stress
end
