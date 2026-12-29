import ProbeSlice
/-! The force criterion for the real compact branch at every fixed depth. -/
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

lemma column_derivative (ok : Solved τ N β C F) (b : ListOf N (p+1)) (s : Finset (Fin (p+1))) :
    ∀ᶠ x : Fin p → ℝ in 𝓝 0, HasDerivAt (sample β F b s ∘ along x)
      (fderiv ℝ (value β F) (spreadMap b s (pad ℝ p x)) (spreadMap b s (pulse 0))) 0 := by
  have q : Tendsto (fun x => spreadMap b s (pad ℝ p x)) (𝓝 0) (𝓝 0) := by
    simpa using! ((spreadMap b s).continuous.comp (pad ℝ p).continuous).tendsto 0
  filter_upwards [q.eventually ((analytic ok).eventually (by simp))] with x dx
  have d := (dx.differentiableAt (by simp)).hasFDerivAt
  rw [← along_zero] at d
  rw [← along_zero]
  exact d.comp_hasDerivAt _ ((spreadMap b s).hasFDerivAt.comp_hasDerivAt _ (along_deriv x))

lemma localized_derivative (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (e : AngleSlot M) (b : ListOf M p) (i : Fin p) :
    ∀ᶠ x in 𝓝 0, HasDerivAt
      (difference (β/l.val) B.output (prepend e b) i.succ 0 ∘ along x)
      (localized B e b i x) 0 := by
  let c := prepend e b
  have q (s : Finset (Fin p)) :
      Tendsto (fun x => spreadMap b s x) (𝓝 0) (𝓝 0) := by simpa using (spreadMap b s).continuous.tendsto 0
  have a := column_derivative ok c
  have d (s) := (q s).eventually (envelope B hb ok e)
  filter_upwards [a univ,a (univ.erase i.succ),a (univ.erase 0),a ((univ.erase i.succ).erase 0),
    d univ,d (univ.erase i)] with x w u v t full cut
  have m := ((w.sub u).sub v).add t
  have f : spreadMap c univ (pad ℝ p x) = spreadMap b univ x := by
    simpa [c] using insert_probe e b x 0
  have h : spreadMap c (univ.erase i.succ) (pad ℝ p x) = spreadMap b (univ.erase i) x := by
    rw [spread_at,spread_at,sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),
      ← spread_at,← spread_at,f,pad_succ]
    simp [c,prepend]
  have n : (0:Fin (p+1)) ∈ univ.erase i.succ := mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm,mem_univ _⟩
  simp only [spread_single,mem_univ,ite_true,n,notMem_erase,ite_false,map_zero,sub_zero,add_zero,
    f,h,show c 0 = e from rfl,full,cut] at m
  exact m

lemma response_of_pairs (hb : 0 < β)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)
    (hr : 0 < ρ) (h : AllPairs (p+1) ρ δ K (β/l.val) B.output) :
    Response B p (ρ/2) δ (2*K/(ρ/2)) := by
  intro e b i
  have a := differentiate hr (h (prepend e b) i.succ 0) (localized_derivative B hb ok e b i)
  have eq : gap (prepend e b) i.succ 0 = span (b i) e := by simp [gap,span,prepend]
  rwa [eq,← mul_assoc,mul_div_right_comm] at a

theorem finite_force (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m p : ℕ, ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
      ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
      Inputs.Stage l τ m (fine l M) β C F → ∀ B : Branch l M β τ F,
      Solved τ M (β/l.val) (Schur.step l M τ C) B.output → Response B p ρ δ K := by
  obtain ⟨δ,d,f⟩ := per_pair hl ht
  refine ⟨δ,d,?_⟩
  intro m p
  obtain ⟨y,K,hy,hk,g⟩ := f (m+1)
  let ρ := y / (((p+1:ℕ):ℝ)+1)
  have hr : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ/2,2*K/(ρ/2),half_pos hr,by positivity,?_⟩
  intro N β C F s B ok
  have hb := (Schur.history (tower_properties (data (Inputs.solved s)).2.1).1).1
  exact response_of_pairs B hb ok hr (g (.step s B ok) (p+1))

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
