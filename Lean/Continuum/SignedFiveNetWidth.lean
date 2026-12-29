import SignedFiveHotRead
/-! Recovery uses only a covering property inside each inverse-coupling cell. -/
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

def meshWidth (δ : ℝ) (q : Mesh 1) := 1 / (scaleCount q ^ 2 * scaleCount q ^ δ)

lemma width_pos (δ : ℝ) (q : Mesh 1) : 0 < meshWidth δ q := by
  have h₀ := count_positive q
  unfold meshWidth
  positivity

def CellNet (δ : ℝ) (P : Mesh 1 → Prop) :=
  ∀ (q : Mesh 1) (x : ℝ), leftEnd q ≤ x → x + meshWidth δ q ≤ rightEnd q →
    ∃ b ∈ Set.Icc x (x+meshWidth δ q), ∃ e : b ∈ betaCell q, P (regrid q b e)

def netFilter (P : Mesh 1 → Prop) (G₁ : Filter ι) (Q : ι → Mesh 1) :=
  G₁ ⊓ Filter.principal {i | P (Q i)}

lemma net_le (P : Mesh 1 → Prop) (G₁ : Filter ι) (Q : ι → Mesh 1) : netFilter P G₁ Q ≤ G₁ :=
  inf_le_left

lemma net_bound {f : ι → ℂ} (a : Tendsto f (netFilter P G₁ Q) (𝓝 z))
    (v : 0 < ε) : ∀ᶠ i in G₁, P (Q i) → ‖f i-z‖ ≤ ε := by
  have h₀ := Metric.tendsto_nhds.mp a ε v
  rw [netFilter,eventually_inf_principal] at h₀
  exact h₀.mono fun i e u => by simpa only [dist_eq_norm] using (e u).le

lemma width_room (L : Period) (h : ℕ) (v : 0 < δ) :
    ∀ᶠ q in approach thermalNode L, leftEnd q + 3^h*meshWidth δ q ≤ rightEnd q := by
  filter_upwards [(ref_infty L).eventually (eventually_ge_atTop ((3:ℝ)^h))] with q y
  have a : 1 ≤ scaleCount q := by linarith [ref_ge q]
  have b₀ := count_positive q
  have g₀ : 3^h*meshWidth δ q ≤ 1 := by
    rw [meshWidth,← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact (y.trans (le_self_pow₀ a (by decide : 2 ≠ 0))).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow a v.le))
  unfold leftEnd rightEnd
  linarith

lemma net_project (u : CellNet δ P) (e : BJet (betaCell q) D h K f)
    (a : leftEnd q + 3^h*meshWidth δ q ≤ rightEnd q)
    (y : ∀ b, ∀ e : b ∈ betaCell q, P (regrid q b e) → ‖f b‖ ≤ ε) :
    ‖f (beta 1 q.a)‖ ≤ 2*(sampleA h*ε + sampleB h*K*(D*meshWidth δ q)^h) := by
  have m₀ (T : ℂ →L[ℝ] ℝ) (p : ∀ z, |T z| ≤ ‖z‖) :
      OftenSmall (leftEnd q) (rightEnd q) (meshWidth δ q) ε (T ∘ f) := by
    intro x d₀ l
    obtain ⟨b,v,t₀,g₀⟩ := u q x d₀ l
    exact ⟨b,v,(p _).trans (y b t₀ g₀)⟩
  have z (T : ℂ →L[ℝ] ℝ) (p : ∀ z, |T z| ≤ ‖z‖) :=
    e.project p (m₀ T p) (width_pos δ q) a (cell_in q)
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    (z Complex.reCLM Complex.abs_re_le_norm) (z Complex.imCLM Complex.abs_im_le_norm))

end YMCS.Marked.Shell.LocalPhase
end
