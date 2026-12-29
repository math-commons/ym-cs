import BroadDyadic

/-!
# At every sufficiently late scale one can restart with the actual multiplicity
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Broad
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open LimitRank (side)
variable {κ K A D μ : ℝ} {σ : Spectrum F}

lemma decays (a : 0 < μ) (B : ℝ) :
    Tendsto (fun t : ℝ => B * exp (-μ*t)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,id_eq,mul_zero,neg_mul] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop a))).const_mul B

lemma small (j : 0 < d) (h : d*M < μ) (b : 0 < M) (A : ℝ) :
    ∀ᶠ t : ℝ in atTop, A*exp (-μ*t) ≤ 1/2 ∧
      factor d*(A*exp (-μ*t)) ≤ allowance d M t := by
  have v : 0 < μ := lt_trans (by positivity) h
  filter_upwards [(decays v A).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    (decays (sub_pos.mpr h) (factor d*A*cost d^4)).eventually_le_const zero_lt_one]
    with t o w
  refine ⟨o,?_⟩
  rw [allowance,le_div_iff₀ (pow_pos (cost_pos d) _)]
  rw [show -(μ-d*M)*t = -μ*t - (-(d:ℝ)*M*t) by ring,exp_sub,← mul_div_assoc,
    div_le_iff₀ (exp_pos _),one_mul] at w
  linarith only [w]

theorem start (h : Fast F z d (pref d) μ) (j : 0 < d) (b : 0 < M) (p : d*M < μ) :
    ∀ᶠ t : ℝ in atTop, startTest F d t M := by
  filter_upwards [eventually_gt_atTop 0,h (2*degree d),small j p b (pref d)] with t v l w
  refine test_from_fit j v b (mul_pos (pref_pos d) (exp_pos _)).le w.1 w.2 ?_
  have i {x : ℝ} (hx : x ∈ wide d) : x*t ∈ Set.Icc t (2*degree d*t) :=
    ⟨le_mul_of_one_le_left v.le hx.1,mul_le_mul_of_nonneg_right hx.2 v.le⟩
  intro x hx y hy
  refine ⟨d,z*(t*(x*t)*(y*t)),j,le_rfl,fun m hm k => ?_⟩
  rw [show (m:ℝ)*(z*(t*(x*t)*(y*t))) = z*(m*t*(x*t)*(y*t)) by ring]
  exact l _ (i (Spectrum.multiple hm k)) _ (i hx) _ (i hy)

#print axioms decays
#print axioms small
#print axioms start

end YMCS.Five.Exterior.Broad
