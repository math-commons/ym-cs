import SignedFiveLadderScale
/-! Floor each target period in complete blocks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

variable {R R₁ : Selection}

variable {A : ℕ → Mesh 1} {D₀ : ℕ → ℝ}

def coarseCount (o : ℕ+) (θ : ℝ) (d : ℕ) (t : ℝ) : ℕ :=
  max 2 ⌊t / rungSize o θ d⌋₊

lemma coarse_ge (o : ℕ+) (θ : ℝ) (d : ℕ) (t : ℝ) : 2 ≤ coarseCount o θ d t :=
  le_max_left _ _

lemma coarse_growth (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1) (h₀ : 0 < t) :
    Tendsto (fun d => coarseCount o θ d t) atTop atTop := by
  have e := rung_small m₀ a v
  refine tendsto_atTop.2 fun j => ?_
  have l := e.const_mul (j:ℝ)
  rw [mul_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds h₀)] with d u₀
  exact le_max_of_le_right (Nat.le_floor ((le_div_iff₀ (rung_size_pos _ _ _)).mpr u₀.le))

lemma coarse_limit (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1) (h₀ : 0 < t) :
    Tendsto (fun d => rungSize o θ d * coarseCount o θ d t) atTop (𝓝 t) := by
  have e := rung_small m₀ a v
  have l := e.const_mul 2
  rw [mul_zero] at l
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ e
  filter_upwards [l.eventually (gt_mem_nhds h₀)] with d u₀
  have p₀ := rung_size_pos o θ d
  have y : 2 ≤ ⌊t / rungSize o θ d⌋₊ :=
    Nat.le_floor ((le_div_iff₀ p₀).mpr (by simpa using u₀.le))
  rw [Real.norm_eq_abs,coarseCount,max_eq_right y,abs_le]
  have z := (le_div_iff₀ p₀).mp (Nat.floor_le (div_pos h₀ p₀).le)
  have w₀ := (div_lt_iff₀ p₀).mp (Nat.lt_floor_add_one (t / rungSize o θ d))
  constructor <;> linarith

end YMCS.Marked.Shell.LocalPhase
end
