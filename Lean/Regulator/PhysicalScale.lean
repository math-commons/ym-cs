import TestAngles

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

lemma high_scale (b ρ : ℝ) :
    highField B η b (ρ • u) (ρ • x) = highField B η (ρ*b) u x := by
  have v : vector (ρ • x) = ρ • vector x := rfl
  simp only [highField,atField,map_smul,v,smul_smul]
  rw [mul_comm b ρ,show η*b*ρ = η*(ρ*b) by ring]

lemma penalty_scale (b : ℝ) :
    (penalty B (ρ*b) η u x:ℂ) = (ρ^2)⁻¹ • (penalty B b η (ρ • u) (ρ • x):ℂ) := by
  simp only [penalty,high_scale,atField,map_smul,smul_smul,Complex.real_smul]
  rw [mul_comm b ρ,← Complex.ofReal_mul,mul_pow]
  congr 1
  ring

include s in
lemma at_scale {N : Shape} (v : AngleSlot N → ℝ) (b : ℝ) :
    atField (ρ*b) (ρ⁻¹ • v) = atField b v := by
  rw [atField,atField,map_smul,smul_smul,show ρ*b*ρ⁻¹ = b by field_simp]

include s e in
theorem physical_scale (j : JetOf b β A J)
    (g : Physical B P L b η J)
    (a : ∀ i, degreePart 1 (L i) = L i) (n : ∀ i, Starts 2 (P.angled i))
    (v : Describes (ρ*b) β A G) :
    LocalData B (adjusted P L ρ) G (ρ*b) η := by
  obtain ⟨w,t,d⟩ := g
  have f : Tendsto (fun z : Variables l M => ρ • z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:Variables l M))).const_smul ρ
  have k : Tendsto (fun z : Variables l M => ρ⁻¹ • w (ρ • z)) (𝓝 0) (𝓝 0) := by
    simpa using (t.comp f).const_smul ρ⁻¹
  refine ⟨_,k,?_⟩
  filter_upwards [f.eventually d,k.eventually boxes,
    (continuous_fst.tendsto _).eventually boxes,
    (continuous_snd.tendsto _).eventually boxes] with z e₁ u₁ hu hx
  obtain ⟨w₀,⟨r,t₁⟩,p₁⟩ := e₁
  refine ⟨shrink_angles P _ _ L s e hu hx a n w₀,⟨r,?_⟩,?_⟩
  · rw [at_scale s,← high_scale]
    exact t₁
  rw [low_scale P _ _ s e L hu hx,read_jet _ j s e v u₁,penalty_scale B]
  simp only [Prod.smul_fst,Prod.smul_snd] at p₁
  rw [p₁,smul_add,smul_comm,smul_inv_smul₀ s.ne']

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
