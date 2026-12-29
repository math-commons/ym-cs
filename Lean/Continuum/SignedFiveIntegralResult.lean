import SignedFiveDyadicProducts
/-! One profile and one sequence of meshes suffice for both rank criteria. -/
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
theorem integral_result (k : ℤ) (p : 0 < τ) (w : 1 < o.val) (t₀ : 0 < θ) (b₀ : θ < 1) :
    ∃ P, Candidate 1 k P ∧ TrueLimit 1 k P ∧ ∀ s : ℝ, 0 < s →
      (∀ u v : ℝ, 0 ≤ v → (integralTest k o p θ s u v ↔
        Five.delta (Five.box P s) ≤ u ∧ Real.exp (Five.logB (Five.box P s)) ≤ v)) ∧
      (integralTest k o p θ s (1/51200) (5/4) → ∀ b : ℝ,
        let F := Five.box (Torus.ObservationGrid.slide P b) s
        LimitRank.Result F 1 ∧ ∀ n : ℕ, ∀ i ∈ Set.Icc ((2:ℝ)^n) (2^n*3),
          ∀ j ∈ Set.Icc ((2:ℝ)^n) (2^n*3), window F i j (2^n) Five.Exterior.rate) ∧
      (∀ r : ℕ, 0 < r → ∀ u v : ℝ, 128*u*((r:ℝ)+1) ≤ 1 → 0 < v →
        ready r v (3440*u) → integralTest k o p θ s u ((r:ℝ)+1/4) → ∀ b : ℝ,
        LimitRank.Result (Five.box (Torus.ObservationGrid.slide P b) s) r) := by
  obtain ⟨P,c,z,_⟩ := YMCS.Descent.common_profile k (show (0:ℝ) < 1 from one_pos)
  have a : Reliable k (activeRoute o p o.val θ) :=
    reliable_route o p (measured_grows o p (grid_unlimited w t₀)) k
  refine ⟨P,c,z,fun s h => ⟨fun u _ i => integral_iff p h c w t₀ b₀ u i,?_,?_⟩⟩
  · intro f
    exact accepted_one a h c w t₀.le b₀ ((integral_screen k p h w t₀ b₀ _ (by norm_num)).mp f)
  intro r j u v l d e f
  exact accepted_band a h c w t₀.le b₀ j l d e
    ((integral_screen k p h w t₀ b₀ _ (by positivity)).mp f)

end YMCS.Marked.Shell.LocalPhase
end
