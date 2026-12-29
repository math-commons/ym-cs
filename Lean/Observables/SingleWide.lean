import SingleVanish

/-!
# Uniform transfer of a vanishing score to moving spatial rectangles
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

variable {G : ι → Box} {v w : ι → ℝ}

lemma interval (U : Ultrafilter ι) (i : ∀ j, v j ∈ Set.Icc (1:ℝ) L) :
    ∃ x ∈ arc (L+1), Tendsto v (U:Filter ι) (𝓝 x) := by
  have h : Set.Icc (1:ℝ) L ∈ U.map v := by
    change ∀ᶠ j in (U:Filter ι), v j ∈ Set.Icc 1 L
    exact Eventually.of_forall i
  obtain ⟨x,k,g⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨x,⟨(by norm_num : (1:ℝ)/4 < 1).trans_le k.1,k.2.trans_lt (lt_add_one _)⟩,g⟩

theorem Family.rectangle (a : Family U G p) (d : 1 ≤ L)
    (i : ∀ j, v j ∈ Set.Icc (1:ℝ) L) (j : ∀ k, w k ∈ Set.Icc (1:ℝ) L)
    (u : 1/2 < t) :
    Tendsto (fun k => wedge (fun s => adjusted (G k) s (v k) (w k)) p t)
      (U:Filter ι) (𝓝 0) := by
  have b : (1:ℝ)/2 ∈ arc (L+1) := ⟨by norm_num,by linarith⟩
  obtain ⟨x,hx,tx⟩ := interval U i
  obtain ⟨y,hy,ty⟩ := interval U j
  have q := a.linesX (v:=fun _ => 1/2) (L:=L+1)
    (fun _ => ⟨le_rfl,by linarith⟩)
  have r := a.linesY (v:=v) (L:=L+1) (fun k =>
    ⟨(by norm_num : (1:ℝ)/2 ≤ 1).trans (i k).1,(i k).2.trans (le_add_of_nonneg_right zero_le_one)⟩)
  exact r.continue_at b (fun s h => q.continue_at (p:=p) b (fun _ m => a.at_square m) h hx tx) u hy ty

lemma score_le (a : Trace F) (b : 0 < t) (i : 0 < x) (j : 0 < y) (p : ℕ) :
    score (fun s => F s x y) p t ≤ (p:ℝ)^p *
      wedge (fun s => adjusted F s x y) p t := by
  rw [← score_adjusted,score_wedge]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_self (by positivity) ?_) _) (wedge_nn ((adjusted_trace a).lists i j).choose_spec b p)
  exact one_le_exp_iff.mpr (adjusted_nn a b i j)

theorem Family.scores (a : Family U G p) (d : 1 ≤ L)
    (i : ∀ j, v j ∈ Set.Icc (1:ℝ) L) (j : ∀ k, w k ∈ Set.Icc (1:ℝ) L)
    (u : 1/2 < t) :
    Tendsto (fun k => score (fun s => G k s (v k) (w k)) p t)
      (U:Filter ι) (𝓝 0) := by
  have h := (a.rectangle d i j u).const_mul ((p:ℝ)^p)
  rw [mul_zero] at h
  have l : 0 < t := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_
    (fun k => score_le (a.tr k) l (one_pos.trans_le (i k).1) (one_pos.trans_le (j k).1) p)
  intro k
  exact score_nn ((a.tr k).lists (one_pos.trans_le (i k).1)
    (one_pos.trans_le (j k).1)).choose_spec l p

#print axioms interval
#print axioms Family.rectangle
#print axioms score_le
#print axioms Family.scores

end YMCS.Five.Exterior.OneSquare
