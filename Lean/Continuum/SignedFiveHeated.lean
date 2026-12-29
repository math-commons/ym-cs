import SignedFiveHeatBins
/-! Products of local observables dominated by twice the surrounding plaquette energy. -/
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

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

inductive Heated : ℕ → (Field N → ℂ) → Prop where
  | empty : Heated 0 (fun _ => 1)
  | insert {n : ℕ} {F G : Field N → ℂ} (h₀ : Heated n F) (x : Site N) (g : HeatFactor G) :
      Heated (n+1) (fun U => G (slide (x-pivot N) U) * F U)

lemma Heated.word (h₀ : Heated n F) : LocalWord n F := by
  induction h₀ with
  | empty => exact word_empty N
  | insert _ x g ih => exact ih.insert x g.1

lemma energy_factor (N : Shape) : HeatFactor (siteEnergy (0 : Site N)) := by
  refine ⟨site_energy_box _,fun U => ?_⟩
  have v : atSlot N (fun _ => (0 : Fin 6)) = 0 := by funext i; simp [atSlot]
  have g : pointCost U 0 ≤ cost 6 U := by
    rw [← v]
    exact single_le_sum (f:=fun x : Slots 6 => pointCost U (atSlot _ x))
      (fun _ _ => point_pos _ _) (mem_univ _)
  rw [siteEnergy,norm_div,Complex.norm_real,Real.norm_of_nonneg (point_pos U _)]
  norm_num
  linarith [point_pos U 0]

lemma Heated.charge (a : Heated n F) (x : Site N) :
    Heated (n+1) (fun U => siteEnergy x U * F U) := by
  have h₀ := a.insert (x+pivot N) (energy_factor N)
  simp_rw [show ∀ U, siteEnergy 0 (slide (x+pivot N-pivot N) U) = siteEnergy x U from
    congrFun (site_energy_shift x)] at h₀
  exact h₀

lemma heated_site (x : Site N) : Heated 1 (siteEnergy x) := by
  simpa only [mul_one] using (Heated.empty (N:=N)).charge x

end YMCS.Marked.Shell.LocalPhase
end
