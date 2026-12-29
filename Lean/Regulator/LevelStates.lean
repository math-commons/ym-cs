import LevelUnique
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

def support (X : ℕ → ℝ) : Set ℕ := {j | 0 < X j}

def energy (X : ℕ → ℝ) (j : ℕ) := -log (X j)

lemma heat_term (h : 0 < X j) :
    exp (-t * energy X j) = X j ^ t := by
  rw [rpow_def_of_pos h,energy,neg_mul_neg,mul_comm]

lemma HeatList.states (h : HeatList f X) (p : 0 < t) :
    HasSum (fun j : support X => exp (-t * energy X j.val)) (exp (f t)) := by
  have d : (support X).indicator (fun j => exp (-t * energy X j)) =
      (fun j => X j ^ t) := by
    funext j
    by_cases b : j ∈ support X
    · rw [Set.indicator_of_mem b]
      exact heat_term b
    · rw [Set.indicator_of_notMem b]
      change ¬0 < X j at b
      rw [le_antisymm (le_of_not_gt b) (h.1 j),zero_rpow p.ne']
  refine (hasSum_subtype_iff_indicator (s := support X)
    (f := fun j => exp (-t * energy X j))).mpr ?_
  rw [d]
  exact h.2.2 _ p

lemma HeatList.no_dust (h : HeatList f X) :
    Tendsto X atTop (𝓝 0) := by
  simpa only [rpow_one] using (h.2.2 1 zero_lt_one).summable.tendsto_atTop_zero

lemma HeatList.below (h : HeatList f X) (B : ℝ) :
    {j ∈ support X | energy X j ≤ B}.Finite := by
  obtain ⟨n,v⟩ := eventually_atTop.mp (h.no_dust.eventually (gt_mem_nhds (exp_pos (-B))))
  refine (Set.finite_Iio n).subset ?_
  rintro i ⟨a,e⟩
  change i < n
  apply lt_of_not_ge
  intro r
  have p : 0 < X i := a
  have z := log_lt_log p (v i r)
  rw [log_exp] at z
  unfold energy at e
  linarith

end
end YMCS.Torus.ShortTrace
