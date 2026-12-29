import SignedFiveNetWidth
/-! Arbitrarily small positive excess over the quadratic derivative cost suffices. -/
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

lemma net_cost (q : Mesh 1) (v K δ : ℝ) (n h : ℕ) :
    sampleB h * (K*scaleCount q^n) * (v*scaleCount q^2*meshWidth δ q)^h =
      (sampleB h*K*v^h)/(scaleCount q ^ (δ*h-n)) := by
  have t₀ := count_positive q
  rw [show v*scaleCount q^2*meshWidth δ q = v/(scaleCount q^δ) by
    unfold meshWidth; field_simp,div_pow,Real.rpow_sub_natCast t₀.ne',Real.rpow_mul_natCast t₀.le,div_div_eq_mul_div]
  ring

lemma net_vanish (a : Tendsto Q G₁ (approach thermalNode L)) (K v : ℝ)
    (y : (n:ℝ) < δ*h) :
    Tendsto (fun i => sampleB h * (K*scaleCount (Q i)^n) *
      (v*scaleCount (Q i)^2*meshWidth δ (Q i))^h) G₁ (𝓝 0) := by
  simp_rw [net_cost]
  exact tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop (sub_pos.mpr y)).comp ((ref_infty L).comp a))

lemma order_exists (n : ℕ) (y : 0 < δ) : ∃ h : ℕ, (n:ℝ) < δ*h := by
  obtain ⟨h,u₀⟩ := exists_nat_gt ((n:ℝ)/δ)
  exact ⟨h,by rw [mul_comm]; exact (div_lt_iff₀ y).mp u₀⟩

lemma SurfaceBound.narrow {G₂ : Filter ι}
    (a : SurfaceBound G₁ Q n h Y₁) (e : G₂ ≤ G₁) : SurfaceBound G₂ Q n h Y₁ := by
  obtain ⟨V,K,u,y⟩ := a
  exact ⟨V,K,u,y.filter_mono e⟩

lemma SurfaceBound.subtract (a : SurfaceBound G₁ Q n h Y₁) (z : ℂ) :
    SurfaceBound G₁ Q n h (fun i x => Y₁ i x-z) := by
  obtain ⟨V,K,v,e⟩ := a
  refine ⟨V,K+‖z‖,v,?_⟩
  filter_upwards [e] with i b
  have r₀ : 1 ≤ scaleCount (Q i) := by linarith [ref_ge (Q i)]
  have d₀ := mul_nonneg v (sq_nonneg (scaleCount (Q i)))
  apply (b.sub (BJet.constant _ d₀ _ z)).more d₀
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r₀))

end YMCS.Marked.Shell.LocalPhase
end
