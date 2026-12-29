import SignedFiveCubeLoss
/-! The entropy test implies uniform separation and rank one independently of pressure. -/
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

theorem cube_result {D : Five.Box} (a : Five.Trace D) (i : cubeCost D ≤ 1/1600) :
    Result D 1 := by
  obtain ⟨S⟩ := spectra a
  obtain ⟨n,h⟩ := one_expands S (cube_control a i)
  have p : 0 < (2:ℝ)^n := by positivity
  obtain ⟨z,w⟩ := h.pressure p
  obtain ⟨A,_,l⟩ := h.cube_limit p w
  have q := h.uniform p w l
  obtain ⟨d,u,v,e⟩ := h.integer p w q
  have r : Stable D 1 := ⟨z,d,u,v,by rwa [← e,Real.log_exp]⟩
  exact r.result a

lemma cube_cancel (P : Period → ℝ) (s b : ℝ) :
    cubeCost (Five.box (Torus.ObservationGrid.slide P b) s) = cubeCost (Five.box P s) := by
  have q (a : ℝ) : Five.box (Torus.ObservationGrid.slide P b) s a a a =
      Five.box P s a a a + (a*s)*(a*s)*(a*s)*b := rfl
  rw [cubeCost,q,q,cubeCost]
  ring

theorem cube_rank (c : Candidate 1 k P) (h : 0 < s) (i : cubeCost (Five.box P s) ≤ 1/1600)
    (b : ℝ) :
    let F := Five.box (Torus.ObservationGrid.slide P b) s
    Result F 1 ∧ ∀ n : ℕ, ∀ x ∈ Set.Icc ((2:ℝ)^n) (2^n*3),
        ∀ y ∈ Set.Icc ((2:ℝ)^n) (2^n*3), window F x y (2^n) Five.Exterior.rate := by
  have w := Five.actual_trace one_pos c h b
  rw [← cube_cancel P s b] at i
  exact ⟨cube_result w i,fun n _ j _ l => rank_one w (cube_control w i) n j l⟩

end YMCS.Marked.Shell.LocalPhase
end
