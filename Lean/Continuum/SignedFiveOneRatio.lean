import SignedFiveRankReadout
/-! The rank-one problem in a single dimensionless quotient. -/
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

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
open Five.Exterior.LimitRank
variable {z A : ℝ}
def weakCube (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∃ᶠ i in atTop, cubeRatio k o p θ s i ≤ 1+ε

theorem small_cube (p : 0 < τ) (c : Candidate 1 k P) (w : 1 < o.val)
    (t₀ : 0 < θ) (b₀ : θ < 1) (h : 0 < s)
    (g : ∃ᶠ i in atTop, cubeRatio k o p θ s i ≤ 1+1/1600) :
    finiteRank P 1 := by
  have i := le_of_tendsto_of_frequently (ratio_limit p c w t₀ b₀ h) g
  have l := Real.add_one_le_exp (cubeCost (Five.box P s))
  have e := (cube_rank c h (by linarith) 0).1
  rw [unslide] at e
  exact ⟨s,h,e⟩

theorem one_ratio (p : 0 < τ) (c : Candidate 1 k P) (w : 1 < o.val)
    (t₀ : 0 < θ) (b₀ : θ < 1) :
    (finiteRank P 1 ↔ weakCube k o p θ) ∧
    (weakCube k o p θ ↔ cubeApproaches k o p θ 1) := by
  have a : finiteRank P 1 → cubeApproaches k o p θ 1 := by
    intro f
    obtain ⟨d,i,l,e⟩ := read_band p c w t₀ b₀ f
    have g : d = 1 := by omega
    simpa [g] using e
  have b : cubeApproaches k o p θ 1 → weakCube k o p θ := by
    intro f ε h
    obtain ⟨s,v,g⟩ := ((eventually_gt_atTop (0:ℝ)).and (f ε h)).exists
    exact ⟨s,v,g.frequently.mono fun _ y₀ => by linarith [(abs_lt.mp y₀).2]⟩
  have e : weakCube k o p θ → finiteRank P 1 := by
    intro f
    obtain ⟨s,v,g⟩ := f (1/1600) (by norm_num)
    exact small_cube p c w t₀ b₀ v g
  exact ⟨⟨fun f => b (a f),e⟩,⟨fun f => a (e f),b⟩⟩

end YMCS.Marked.Shell.LocalPhase
end
