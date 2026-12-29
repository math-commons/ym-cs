import TorusStressTogether
/-! A strictly positive tolerance in the effective count works on the full growing family. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
open Shell.Unpaired Shell.MarkFlow
open Real

open Five.Exterior Five.Exterior.LimitRank
variable {B H K T : ℝ} {r : ℕ}

lemma effective_uniform (c : Candidate 1 k P) (w : finiteRank P r) (a : 2 ≤ K)
    {ε : ℝ} (l₀ : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ x ∈ Set.Icc B (K*B), ∀ y ∈ Set.Icc B (K*B),
      effective (slice (relative P 1) x y) B < (r:ℝ)+ε := by
  obtain ⟨z,d,μ,p,b,_,u,_⟩ := unit_result c w
  have i : (0:ℝ) < d := by exact_mod_cast p
  have j : log d < log ((r:ℝ)+ε) :=
    log_lt_log i (by linarith only [l₀,show (d:ℝ) ≤ r by exact_mod_cast b])
  let δ := (log ((r:ℝ)+ε) - log d)/4
  have e : 0 < δ := by unfold δ; linarith
  filter_upwards [u K δ e,eventually_gt_atTop 0] with B h v x m y n
  have t := mul_le_mul_of_nonneg_right a v.le
  have u₁ := (abs_lt.mp (h B ⟨le_rfl,by linarith⟩ _ m _ n)).2
  have u₂ := (abs_lt.mp (h (2*B) ⟨by linarith,t⟩ _ m _ n)).1
  rw [effective,← exp_log (by positivity : 0 < (r:ℝ)+ε),exp_lt_exp]
  unfold LimitRank.excess at u₁ u₂
  unfold slice
  unfold δ at u₁ u₂
  linarith only [j,u₁,u₂]

lemma every_pair {A : ι → ℝ → ℝ → Prop} (a : B ≤ T)
    (h : ∀ x ∈ Set.Icc B T, ∀ y ∈ Set.Icc B T, ∀ᶠ i in l, A i x y) :
    ∀ᶠ i in l, ∀ x y, threePairs B T x y → A i x y := by
  have u : B ∈ Set.Icc B T := ⟨le_rfl,a⟩
  have v : T ∈ Set.Icc B T := ⟨a,le_rfl⟩
  filter_upwards [h _ u _ u,h _ u _ v,h _ v _ v] with i p q r x y b
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

end YMCS.Marked.Stress
end
