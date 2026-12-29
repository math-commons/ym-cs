import SignedFiveRungNode
/-! The same marked layout works at all sites and through arbitrary periodic seams. -/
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

def rungObs (o : ℕ+) (θ : ℝ) (X : Samples n) (d : ℕ) : Observation 1 n :=
  ⟨rungGrid o θ X.1 d,fun j i => rungNode o θ d (X.1 i) (X.2 j i),
    fun j i => ⌊X.2 j i⌋⟩

lemma rung_mark_divides (o : ℕ+) (θ : ℝ) (X : Samples n) (d : ℕ) (j : Fin n) (i : Axis) :
    rungBlock o θ d ∣ ((rungObs o θ X d).node j i).val := by
  change rungBlock o θ d ∣ (rungNode o θ d (X.1 i) (X.2 j i)).val
  rw [rung_val]
  exact dvd_mul_right _ _

lemma rung_locations (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1) (l : X.1 ∈ sizes) :
    Tendsto (fun d => (sample (rungObs o θ X d)).2) atTop (𝓝 X.2) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_
  have y := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (coarse_growth m₀ a v (l i))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun d => norm_nonneg _) (fun d => ?_)
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop y)
  rw [Real.norm_eq_abs]
  change |((rungNode o θ d (X.1 i) (X.2 j i)).val:ℝ)/(rungSide o θ d (X.1 i)).val +
    ⌊X.2 j i⌋ - X.2 j i| ≤ _
  rw [rung_fraction]
  exact place_close _ (lt_of_lt_of_le (by decide) (coarse_ge _ _ _ _))

lemma rung_obs_limit (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1) (l : X.1 ∈ sizes) :
    Tendsto (rungObs o θ X) atTop (approach fieldNode X) := by
  have h₀ := (tendsto_comap_iff.mp (rung_grid_limit m₀ a v l)).snd_nhds
  exact tendsto_comap_iff.mpr (ladder_small.prodMk_nhds
    (h₀.prodMk_nhds (rung_locations (X:=X) m₀ a v l)))

theorem rung_words (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1) (l : X.1 ∈ sizes) :
    Tendsto (rungObs o θ X) atTop
      (netFilter ExactCount (strideNode (blockPower o.val θ) univ X) Observation.grid) :=
  tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨rung_obs_limit m₀ a v l,
    tendsto_principal.mpr (.of_forall fun d i _ => rung_divides o θ X.1 d i)⟩,
    tendsto_principal.mpr (.of_forall fun d => rung_exact o θ X.1 d)⟩

end YMCS.Marked.Shell.LocalPhase
end
