import SeparatePrices
/-!
Mixed derivatives of the normalized classical value in the original link chart.
All ray expansions follow from Solved, with no uniform Taylor radius required here.
-/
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

abbrev Vars (N : Shape) := AngleSlot N → ℝ
abbrev ListOf (N : Shape) (p : ℕ) := Fin p → AngleSlot N

def value (β : ℝ) (F : Field N → ℝ) (u : Vars N) : ℝ :=
  F (lift (assemble N u)) / β

lemma analytic (old : Solved τ N β C F) : ContDiffAt ℝ ω (value β F) 0 := by
  have hf := (data old).2.2.1
  have z : ContDiffAt ℝ ω (F ∘ lift) (assemble N 0) := by rw [map_zero]; exact hf
  exact (z.comp _ (assemble N).contDiff.contDiffAt).div_const _

lemma ray (β : ℝ) (F : Field N → ℝ) (u : Vars N) (s : ℝ) :
    action β F u s = ↑(value β F (s • u)) := by
  simp [action,normalized,atField,normalizedAction,value]

def diag (β : ℝ) (F : Field N → ℝ) (u : Vars N) (p : ℕ) : ℂ :=
  ↑(iteratedFDeriv ℝ p (value β F) 0 (fun _ => u) / (p.factorial:ℝ))

theorem expansion (old : Solved τ N β C F) (u : Vars N) :
    Jet.Expands (action β F u) (diag β F u) := by
  obtain ⟨P,r,h⟩ := (analytic old).analyticAt
  have term (s : ℝ) (i : ℕ) :
      (s:ℂ)^i * diag β F u i = ↑(P i (fun _ => s • u)) := by
    have b := (P i).map_smul_univ (fun _ => s) (fun _ => u)
    rw [b,prod_const,card_univ,Fintype.card_fin,smul_eq_mul,diag,← h.factorial_smul,nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast i.factorial_ne_zero), Complex.ofReal_mul,
      Complex.ofReal_pow]
  have e (s : ℝ) : Jet.poly 4 (diag β F u) s = ↑(P.partialSum 5 (s • u)) := by
    simp only [Jet.poly,term,FormalMultilinearSeries.partialSum,Complex.ofReal_sum]
  obtain ⟨L,b⟩ := Asymptotics.isBigO_iff.mp
    (HasFPowerSeriesAt.isBigO_sub_partialSum_pow (f := value β F) (p := P)
      (x := 0) ⟨r,h⟩ 5)
  have lim : Tendsto (fun s : ℝ => s • u) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have t : Continuous (fun s : ℝ => s • u) := by fun_prop
      simpa using t.tendsto (0:ℝ))
  have small : Tendsto (fun s : ℝ => L * ‖u‖^5 * ‖s‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have t : Continuous (fun s : ℝ => L * ‖u‖^5 * ‖s‖) := by fun_prop
      simpa using t.tendsto (0:ℝ))
  apply squeeze_zero_norm' _ small
  filter_upwards [lim.eventually b,self_mem_nhdsWithin] with s hs ns
  have nz : s ≠ 0 := ns
  simp only [zero_add,norm_pow,norm_smul,norm_mul,norm_norm] at hs
  rw [ray,e,← Complex.ofReal_sub,norm_div,norm_pow,Complex.norm_real,Complex.norm_real]
  rw [div_le_iff₀ (by positivity)]
  exact hs.trans_eq (by ring)

def unit (j : AngleSlot N) : Vars N := Pi.single j 1

def derivative (β : ℝ) (F : Field N → ℝ) {p : ℕ} (b : ListOf N p) : ℝ :=
  iteratedFDeriv ℝ p (value β F) 0 (fun i => unit (b i))

lemma split_inputs (u : Vars N) : ∑ i, u i • unit i = u := by
  funext i
  simp [Finset.sum_apply,unit,Pi.single_apply,mul_ite]

theorem ordered (β : ℝ) (F : Field N → ℝ) (u : Vars N) (p : ℕ) :
    diag β F u p =
      ↑(∑ b : ListOf N p, derivative β F b / (p.factorial:ℝ) * ∏ i, u (b i)) := by
  let T := iteratedFDeriv ℝ p (value β F) 0
  have e := T.map_sum (α := fun _ => AngleSlot N) (fun _ j => u j • unit j)
  simp only [split_inputs] at e
  unfold diag
  apply congrArg Complex.ofReal
  rw [e,Finset.sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [T.map_smul_univ (fun i => u (b i)) (fun i => unit (b i)),smul_eq_mul]
  change (_ * derivative β F b) / _ = _
  ring

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
