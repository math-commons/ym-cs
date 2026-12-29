import SignedFiveRungSides
/-! A specific block-aligned rectangle at every dyadic reference count. -/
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

def rungSide (o : ℕ+) (θ : ℝ) (d : ℕ) (t : ℝ) : ℕ+ :=
  ⟨rungBlock o θ d * coarseCount o θ d t,
    Nat.mul_pos (rung_pos _ _ _) (lt_of_lt_of_le (by decide) (coarse_ge _ _ _ _))⟩

def rungGrid (o : ℕ+) (θ : ℝ) (L : Period) (d : ℕ) : Mesh 1 :=
  {ladderUnit d with
    sides := fun i => rungSide o θ d (L i)
    counts := fun i => (coarse_ge o θ d (L i)).trans
      (Nat.le_mul_of_pos_left _ (rung_pos _ _ _))}

lemma rung_exact (o : ℕ+) (θ : ℝ) (L : Period) (d : ℕ) :
    ExactCount (rungGrid o θ L d) := rfl

lemma rung_level (o : ℕ+) (θ : ℝ) (L : Period) (d : ℕ) :
    ladderIndex (rungGrid o θ L d) = d+1 :=
  Nat.log_pow (by decide : 1 < 2) _

lemma rung_divides (o : ℕ+) (θ : ℝ) (L : Period) (d : ℕ) :
    Divisible o θ (rungGrid o θ L d) := fun _ => dvd_mul_right (rungBlock o θ d) _

lemma rung_grid_limit (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1) (l : L ∈ sizes) :
    Tendsto (rungGrid o θ L) atTop (approach thermalNode L) := by
  have e : Tendsto (fun d => lengths (rungGrid o θ L d)) atTop (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun i => (coarse_limit m₀ a v (l i)).congr fun d => ?_
    change (ladderUnit d).a * rungBlock o θ d * coarseCount o θ d (L i) =
      (ladderUnit d).a * ((rungBlock o θ d * coarseCount o θ d (L i) : ℕ):ℝ)
    rw [Nat.cast_mul,mul_assoc]
  exact tendsto_comap_iff.mpr (ladder_small.prodMk_nhds e)

theorem rung_first (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1) (l : L ∈ sizes) :
    Tendsto (rungGrid o θ L) atTop (netFilter ExactCount (aligned o θ L) id) :=
  tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨rung_grid_limit m₀ a v l,
    tendsto_principal.mpr (.of_forall (rung_divides _ _ _))⟩,
    tendsto_principal.mpr (.of_forall (rung_exact _ _ _))⟩

end YMCS.Marked.Shell.LocalPhase
end
