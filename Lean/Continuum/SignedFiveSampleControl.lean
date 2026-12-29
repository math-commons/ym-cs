import SignedFiveSamplingGrid
/-! Polynomial sampling step and the interpolation remainder at the original coupling. -/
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

lemma project_norm (e : BJet (betaCell q) D h K f)
    (a : leftEnd q + 3^h*deltaBeta q ≤ rightEnd q)
    (y : ∀ b ∈ betaCell q, IndexedBeta q b → ‖f b‖ ≤ ε) :
    ‖f (beta 1 q.a)‖ ≤ 2*(sampleA h*ε + sampleB h*K*(D*deltaBeta q)^h) := by
  have z (P : ℂ →L[ℝ] ℝ) (p : ∀ z, |P z| ≤ ‖z‖) :=
    e.project p (mesh_sample q p y) (delta_positive q) a (cell_in q)
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    (z Complex.reCLM Complex.abs_re_le_norm) (z Complex.imCLM Complex.abs_im_le_norm))

lemma mesh_room (L : Period) (h : ℕ) :
    ∀ᶠ q in approach thermalNode L, leftEnd q + 3^h*deltaBeta q ≤ rightEnd q := by
  filter_upwards [(ref_infty L).eventually (eventually_ge_atTop ((3:ℝ)^h))] with q y
  have a : 1 ≤ scaleCount q := by linarith [ref_ge q]
  have g : 3^h*deltaBeta q ≤ 1 := by
    rw [deltaBeta,← mul_div_assoc,mul_one,div_le_one (pow_pos (count_positive q) _)]
    exact y.trans (le_self_pow₀ a (by decide))
  unfold leftEnd rightEnd
  linarith

lemma sampling_cost (q : Mesh 1) (v K : ℝ) (n : ℕ) :
    sampleB (n+1) * (K*scaleCount q^n) * (v*scaleCount q^3*deltaBeta q)^(n+1) =
      (sampleB (n+1)*K*v^(n+1))/scaleCount q := by
  have t₀ := count_positive q
  rw [show v*scaleCount q^3*deltaBeta q = v/scaleCount q by unfold deltaBeta; field_simp,
    div_pow,pow_succ (scaleCount q)]
  field_simp

end YMCS.Marked.Shell.LocalPhase
end
