import ForceTest
/-! A spare probe at zero leaves the radius and the price unchanged. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}

def pad (𝕜 : Type) [NontriviallyNormedField 𝕜] (p : ℕ) : (Fin p → 𝕜) →L[𝕜] (Fin (p+1) → 𝕜) :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun j => ContinuousLinearMap.proj j))

lemma pad_succ {𝕜 : Type} [NontriviallyNormedField 𝕜] (z : Fin p → 𝕜) (i : Fin p) :
    pad 𝕜 p z i.succ = z i := by simp [pad]

lemma pad_zero {𝕜 : Type} [NontriviallyNormedField 𝕜] (z : Fin p → 𝕜) :
    pad 𝕜 p z 0 = 0 := by simp [pad]

lemma pad_norm (z : Fin p → ℂ) : ‖pad ℂ p z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  cases i using Fin.cases with
  | zero => rw [pad_zero,norm_zero]; exact norm_nonneg _
  | succ i => rw [pad_succ]; exact norm_le_pi_norm z i

lemma pad_real (x : Fin p → ℝ) :
    realAxes (p+1) (pad ℝ p x) = pad ℂ p (realAxes p x) := by
  funext i
  change (↑(pad ℝ p x i) : ℂ) = _
  cases i using Fin.cases with
  | zero => simp only [pad_zero,Complex.ofReal_zero]
  | succ i => rw [pad_succ,pad_succ]; rfl

lemma restrict_zero {f : (Fin (p+1) → ℝ) → ℝ} (h : Extension ρ K f) :
    Extension ρ K (f ∘ pad ℝ p) := by
  obtain ⟨H,a,b,c⟩ := h
  have inc : Set.MapsTo (pad ℂ p) (ball 0 ρ) (ball 0 ρ) := by
    intro z hz
    simp only [mem_ball,dist_zero_right] at hz ⊢
    exact (pad_norm z).trans_lt hz
  refine ⟨H ∘ pad ℂ p,fun z hz => (a _ (inc hz)).comp ((pad ℂ p).analyticAt z),
    fun _ hz => b _ (inc hz),?_⟩
  have t : Tendsto (pad ℝ p) (𝓝 0) (𝓝 0) := by simpa using (pad ℝ p).continuous.tendsto 0
  filter_upwards [t.eventually c] with x hx
  simpa only [Function.comp_apply,pad_real] using hx

def prepend (e : AngleSlot N) (b : ListOf N p) : ListOf N (p+1) := Fin.cons e b

lemma insert_probe (e : AngleSlot N) (b : ListOf N p) (x : Fin p → ℝ) (s : ℝ) :
    spreadMap (prepend e b) univ (pad ℝ p x + s • pulse 0) =
      spreadMap b univ x + s • unit e := by
  rw [spread_at,spread_at,Fin.sum_univ_succ,add_comm]
  simp [prepend,pulse,pad_zero,pad_succ]

lemma shorten (h : Response B (p+1) ρ δ K) : Response B p ρ δ K := by
  intro e b i
  have q := restrict_zero (h e (prepend e b) i.succ)
  have eq : localized B e (prepend e b) i.succ ∘ pad ℝ p = localized B e b i := by
    funext x
    have g := insert_probe e b x 0
    rw [zero_smul,zero_smul,add_zero,add_zero] at g
    simp only [localized,Function.comp_apply,Pi.sub_apply,g]
    rw [spread_at _ (univ.erase i.succ),spread_at _ (univ.erase i),sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),
      ← spread_at,← spread_at,g,pad_succ]
    simp [prepend]
  rw [eq] at q
  simpa only [prepend,Fin.cons_succ] using q

lemma fewer (h : ForceTest l τ (p+1)) : ForceTest l τ p := by
  obtain ⟨ρ,δ,K,a,d,k,g⟩ := h
  exact ⟨_,_,_,a,d,k,fun s B ok => shorten B (g s B ok)⟩

theorem both_jets (hl : 2 ≤ l.val) (ht : 0 < τ) (h : ForceTest l τ 3) :
    Uniform l τ 3 ∧ Uniform l τ 4 :=
  ⟨via_observable hl ht (p := 2) (by decide) (fewer h),via_observable hl ht (by decide) h⟩

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
