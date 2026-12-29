import CloverShellFailRateReady
/-! Convert the moving physical periods to the side and volume hypotheses used by the scalar calibration. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)

def boxRatio (L : Period) := (∏ j, L j) / 4^3

lemma ratio_limit (x : Tendsto Q G (approach thermalNode L)) :
    Tendsto (fun i => Forest.count (Q i).sides / (beta 1 (Q i).a)^3) G (𝓝 (boxRatio L)) := by
  refine ((both_volumes x).1.div_const (4^3:ℝ)).congr fun i => ?_
  simp only [beta,mul_one,div_pow,div_div_eq_mul_div]

lemma floor_limit (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L)) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ i in G, SideFloor s (beta 1 (Q i).a) (Q i).sides := by
  obtain ⟨j,_,e⟩ := exists_min_image univ L univ_nonempty
  have h := w j
  refine ⟨L j / 8,by positivity,eventually_all.mpr fun d => ?_⟩
  have l : Tendsto (fun i => lengths (Q i)) G (𝓝 L) := (tendsto_comap_iff.mp x).snd_nhds
  have u : L j/2 < L d := (half_lt_self h).trans_le (e d (mem_univ d))
  filter_upwards [(tendsto_pi_nhds.mp l d).eventually (lt_mem_nhds u)] with i b
  change L j / 2 < (Q i).a * ((Q i).sides d).val at b
  rw [beta,mul_one,← mul_div_assoc,div_le_iff₀ (Q i).pos,mul_comm _ (Q i).a]
  linarith
end MarkFlow

end YMCS.Marked.Shell
end
