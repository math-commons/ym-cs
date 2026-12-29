import SignedFiveDyadic
/-! Use the same prescribed stride as in the signed integration theorem. -/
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

lemma ladder_small :
    Tendsto (fun d => (ladderUnit d).a) atTop (𝓝 0) := by
  have a : Tendsto (fun d : ℕ => (2:ℝ)^d * 2) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).atTop_mul_const (by norm_num)
  exact a.inv_tendsto_atTop.congr fun d => by simp [ladderUnit,ladderCount,pow_succ]

lemma ladder_unit_length (d : ℕ) : lengths (ladderUnit d) = fun _ => 1 := by
  funext i
  have e := count_positive (ladderUnit d)
  exact inv_mul_cancel₀ e.ne'

lemma ladder_unit_limit :
    Tendsto ladderUnit atTop (approach thermalNode (fun _ => 1)) := by
  have l : Tendsto (fun d => lengths (ladderUnit d)) atTop (𝓝 (fun _ => 1)) :=
    tendsto_const_nhds.congr fun d => (ladder_unit_length d).symm
  exact tendsto_comap_iff.mpr (ladder_small.prodMk_nhds l)

def rungBlock (o : ℕ+) (θ : ℝ) (d : ℕ) := radixStep o.val θ (ladderUnit d)
def rungSize (o : ℕ+) (θ : ℝ) (d : ℕ) := (ladderUnit d).a * rungBlock o θ d

lemma rung_pos (o : ℕ+) (θ : ℝ) (d : ℕ) : 0 < rungBlock o θ d :=
  pow_pos o.pos _

lemma rung_size_pos (o : ℕ+) (θ : ℝ) (d : ℕ) : 0 < rungSize o θ d :=
  mul_pos (ladderUnit d).pos (by exact_mod_cast rung_pos o θ d)

lemma rung_small (m₀ : 1 < o.val) (a : 0 ≤ θ) (v₁ : θ < 1) :
    Tendsto (rungSize o θ) atTop (𝓝 0) :=
  (radix_small m₀ a v₁ (fun _ => 1)).2.comp ladder_unit_limit

end YMCS.Marked.Shell.LocalPhase
end
