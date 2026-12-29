import SignedFiveCellMotion
/-! Transport the thermal and marked filters across arbitrary in-cell changes. -/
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

lemma respace (h : Tendsto Q G₁ (approach thermalNode L))
    (e : ∀ i, u₁ i ∈ betaCell (Q i)) :
    Tendsto (fun i => regrid (Q i) (u₁ i) (e i)) G₁ (approach thermalNode L) := by
  have y := grid_factor h e
  have z : Tendsto (fun i => (Q i).a) G₁ (𝓝 0) := (spacing L).comp h
  have v := y.mul z
  rw [one_mul] at v
  have a : Tendsto (fun i => (regrid (Q i) (u₁ i) (e i)).a) G₁ (𝓝 0) :=
    v.congr fun i => div_mul_cancel₀ _ (Q i).pos.ne'
  have w : Tendsto (fun i => lengths (Q i)) G₁ (𝓝 L) := (tendsto_comap_iff.mp h).snd_nhds
  have b : Tendsto (fun i => lengths (regrid (Q i) (u₁ i) (e i))) G₁ (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun d => ?_
    have u₀ := y.mul (tendsto_pi_nhds.mp w d)
    rw [one_mul] at u₀
    exact u₀.congr fun i => by rw [lengths,← mul_assoc,div_mul_cancel₀ _ (Q i).pos.ne']; rfl
  exact tendsto_comap_iff.mpr (a.prodMk_nhds b)

def replaceGrid (o : Observation 1 n) (b : ℝ) (e : b ∈ betaCell o.grid) : Observation 1 n :=
  ⟨regrid o.grid b e,o.node,o.turns⟩

lemma resample {O : ι → Observation 1 n} (h : Tendsto O G₁ (approach fieldNode X))
    (e : ∀ i, u₁ i ∈ betaCell (O i).grid) :
    Tendsto (fun i => replaceGrid (O i) (u₁ i) (e i)) G₁ (approach fieldNode X) := by
  have a := tendsto_comap_iff.mp (respace ((grid_tends X).comp h) e)
  exact tendsto_comap_iff.mpr (a.fst_nhds.prodMk_nhds
    (a.snd_nhds.prodMk_nhds (tendsto_comap_iff.mp h).snd_nhds.snd_nhds))

end YMCS.Marked.Shell.LocalPhase
end
