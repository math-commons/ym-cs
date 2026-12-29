import PatchCross

/-!
# The real averaging branch is selected uniformly on the terminal chart
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}


def mix (w : ι → ℂ) (B : ι → Blocks R) : Blocks R :=
  ∑ i, w i • B i

lemma mix_sub (h : ∑ i, z₁ i = 1) (f : ι → Blocks R) (A : Blocks R) :
    mix z₁ f - A = mix z₁ (fun i => f i - A) := by
  simp only [mix,smul_sub,sum_sub_distrib,← Finset.sum_smul,h,one_smul]

lemma mix_diff (z : ι → ℂ) (f g : ι → Blocks R) :
    mix z f - mix z g = mix z (fun i => f i - g i) := by
  simp only [mix,smul_sub,sum_sub_distrib]

lemma mix_right (z : ι → ℂ) (f : ι → Blocks R) (A : Blocks R) :
    mix z f * A = mix z (fun i => f i * A) := by
  simp only [mix,Finset.sum_mul,smul_mul_assoc]

lemma mix_value (z : ι → ℂ) (f : ι → Blocks R) (a : α) (V : Field (R.grid a)) :
    mix z f a V = Prediction.avg z (fun i => f i a V) := by
  ext i j
  simp [mix,Finset.sum_apply,Prediction.avg,Matrix.sum_apply]

lemma fast_mix (z : ι → ℂ) {f : ι → Blocks R} (h : ∀ i, Fast R n (f i)) :
    Fast R n (mix z f) :=
  fast_sum _ (fun i _ => (h i).scale (z i))

lemma Holds.tiny (e : 0 < n) (h : Holds R n f) {u : ℝ} (a : 0 < u) :
    ∀ᶠ j in R.along, ∀ V, InPatch p V → ‖f j V‖ < u := by
  obtain ⟨C,_,b⟩ := h.point
  have t : Tendsto (fun j => C*R.t j^n) R.along (𝓝 0) := by
    simpa only [zero_pow e.ne',mul_zero] using (R.tends.pow n).const_mul C
  filter_upwards [b,t.eventually (gt_mem_nhds a)] with j q v V y
  exact (q V y).trans_lt v

lemma Fast.det_diff (h : Fast R n (A-1)) :
    Holds R n (fun a U => (A a U).det - 1) := by
  have x := (h.det.weaken (Nat.le_add_right n n)).add h.trace
  convert x using 1
  funext a U
  change (A a U).det - 1 = (A a U-1).det + (A a U-1).trace
  rw [det_offset,Matrix.trace_sub,show (1:Block).trace = 1+1 by norm_num]
  ring

theorem Fast.choose (h : Fast R 2 (A-1)) :
    ∀ᶠ a in R.along, ∀ V, InPatch p V → 1/2 ≤ Prediction.size (A a V) := by
  filter_upwards [h.det_diff.tiny (by decide) (by norm_num : (0:ℝ) < 1/2)] with a b V z
  have q := (Complex.abs_re_le_norm _).trans_lt (b V z)
  rw [Complex.sub_re,Complex.one_re] at q
  exact Real.le_sqrt_of_sq_le (by linarith [(abs_lt.mp q).1])

#print axioms mix_sub
#print axioms mix_diff
#print axioms mix_right
#print axioms mix_value
#print axioms fast_mix
#print axioms Holds.tiny
#print axioms Fast.det_diff
#print axioms Fast.choose

end YMCS.Marked.XJ.Match.Compatible.LocalLift
