import ProbeCauchy
/-!
A local adaptation of the two distinguished arguments in A–S.
Freeze either or both probe variables. Their four-term difference
preserves the full mixed derivative even when the physical bonds coincide.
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

variable {p : ℕ} {r δ K : ℝ} {l : ℕ+}

def spreadMap (b : ListOf N p) (s : Finset (Fin p)) : (Fin p → ℝ) →L[ℝ] Vars N :=
  ∑ i ∈ s, (ContinuousLinearMap.proj i : (Fin p → ℝ) →L[ℝ] ℝ).smulRight (unit (b i))

lemma spread_at (b : ListOf N p) (s : Finset (Fin p)) (t : Fin p → ℝ) :
    spreadMap b s t = ∑ i ∈ s, t i • unit (b i) := by
  rw [spreadMap,_root_.sum_apply]; rfl

lemma spread_single (b : ListOf N p) (s : Finset (Fin p)) (i : Fin p) :
    spreadMap b s (pulse i) = if i ∈ s then unit (b i) else 0 := by
  rw [spread_at]
  by_cases h : i ∈ s
  · rw [sum_eq_single_of_mem i h,if_pos h,pulse,Pi.single_eq_same,one_smul]
    intro j _ e
    rw [pulse,Pi.single_eq_of_ne e,zero_smul]
  · rw [if_neg h]
    refine sum_eq_zero fun j hj => ?_
    rw [pulse,Pi.single_eq_of_ne (show j ≠ i from by rintro rfl; contradiction),zero_smul]

def sample (β : ℝ) (F : Field N → ℝ) (b : ListOf N p) (s : Finset (Fin p)) :=
  value β F ∘ spreadMap b s

def difference (β : ℝ) (F : Field N → ℝ) (b : ListOf N p) (i j : Fin p) :=
  sample β F b univ - sample β F b (univ.erase i) -
    sample β F b (univ.erase j) + sample β F b ((univ.erase i).erase j)

lemma smooth (old : Solved τ N β C F) (b : ListOf N p) (s : Finset (Fin p)) :
    ContDiffAt ℝ p (sample β F b s) 0 := by
  apply ContDiffAt.comp _ _ ((spreadMap b s).contDiff.contDiffAt)
  rw [map_zero]; exact (analytic old).of_le (by simp)

lemma smooth_difference (old : Solved τ N β C F) (b : ListOf N p) (i j : Fin p) :
    ContDiffAt ℝ p (difference β F b i j) 0 := by
  have h := smooth old b
  exact (((h _).sub (h _)).sub (h _)).add (h _)

lemma sampled (old : Solved τ N β C F) (b : ListOf N p) (s : Finset (Fin p)) :
    iteratedFDeriv ℝ p (sample β F b s) 0 pulse =
      iteratedFDeriv ℝ p (value β F) 0 (fun i => if i ∈ s then unit (b i) else 0) := by
  rw [sample,right ((analytic old).of_le (by simp))]
  simp only [spread_single]

lemma frozen (old : Solved τ N β C F) (b : ListOf N p) {s : Finset (Fin p)}
    {i : Fin p} (e : i ∉ s) : iteratedFDeriv ℝ p (sample β F b s) 0 pulse = 0 := by
  rw [sampled old]
  exact ContinuousMultilinearMap.map_coord_zero _ i (if_neg e)

lemma cancels (old : Solved τ N β C F) (b : ListOf N p) (i j : Fin p) :
    iteratedFDeriv ℝ p (difference β F b i j) 0 pulse = derivative β F b := by
  have a := smooth old b univ
  have c := smooth old b (univ.erase i)
  have d := smooth old b (univ.erase j)
  have e := smooth old b ((univ.erase i).erase j)
  have ac : ContDiffAt ℝ p (sample β F b univ - sample β F b (univ.erase i)) 0 := a.sub c
  have acd : ContDiffAt ℝ p (sample β F b univ - sample β F b (univ.erase i) -
      sample β F b (univ.erase j)) 0 := ac.sub d
  rw [difference,iteratedFDeriv_add_apply acd e,iteratedFDeriv_sub_apply ac d,
    iteratedFDeriv_sub_apply a c]
  simp only [_root_.add_apply,_root_.sub_apply]
  rw [frozen old b (notMem_erase i _),frozen old b (notMem_erase j univ),
    frozen old b (notMem_erase j (univ.erase i)),sampled old]
  simp only [sub_zero,add_zero,mem_univ,ite_true,derivative]

def gap (b : ListOf N p) (i j : Fin p) :=
  univ.sup fun a => (Ward.Path.offset (b i).1.1 (b j).1.1 a).natAbs

lemma farthest (hp : 2 ≤ p) (b : ListOf N p) :
    ∃ i j, i ≠ j ∧ gap b i j = diameter b := by
  let u : Fin p := ⟨0,by omega⟩
  let v : Fin p := ⟨1,by omega⟩
  have ne : (univ : Finset (Fin p)).Nonempty := ⟨u,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ ne (fun i => univ.sup (gap b i))
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup univ ne (gap b i)
  have eq : diameter b = gap b i j := hi.trans hj
  by_cases e : i = j
  · subst j
    have d : diameter b = 0 := eq.trans (by simp [gap,Ward.Path.offset])
    refine ⟨u,v,by simp [u,v],le_antisymm ?_ (by rw [d]; exact Nat.zero_le _)⟩
    exact Finset.sup_le fun a _ => axis_bound b u v a
  · exact ⟨i,j,e,eq.symm⟩
/-- The two distinguished probes can be taken to be the farthest pair.
Only their four-term difference needs a common radius. -/
def Interaction (p : ℕ) (ρ δ K β : ℝ) (F : Field N → ℝ) : Prop :=
  ∀ (b : ListOf N p) (i j : Fin p), i ≠ j → gap b i j = diameter b →
    Extension ρ (K * Real.exp (-δ * gap b i j)) (difference β F b i j)

theorem decay (hp : 2 ≤ p) (old : Solved τ N β C F) (hr : 0 < r)
    (h : Interaction p r δ K β F) :
    Decay p δ (K * (2 / (r / (p+1:ℝ)))^p) β F := by
  let s := r/(p+1:ℝ)
  have hs : 0 < s := by unfold s; positivity
  have e : (p+1:ℝ)*s = r := mul_div_cancel₀ _ (by positivity)
  intro b
  obtain ⟨i,j,d,a⟩ := farthest hp b
  have u := h b i j d a
  rw [a,← e] at u
  rw [← cancels old b i j]
  exact (extract (smooth_difference old b i j) hs u).trans_eq (by unfold s; ring)

def SparseTest (l : ℕ+) (τ : ℝ) (p : ℕ) : Prop :=
  ∃ ρ δ K : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 ≤ K ∧
    ∀ {m : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ m (fine l M) β C F → Interaction p ρ δ K β F

theorem across (hp : 2 ≤ p) (h : SparseTest l τ p) : Across l τ p := by
  obtain ⟨ρ,δ,K,a,d,k,g⟩ := h
  exact ⟨δ,K * (2 / (ρ / (p+1:ℝ)))^p,d,by positivity,
    fun s => decay hp (Inputs.solved s) a (g s)⟩

theorem cubic_of_sparse (h : SparseTest l τ 3) : Uniform l τ 3 := cubic (across (by decide) h)
theorem quartic_of_sparse (h : SparseTest l τ 4) : Uniform l τ 4 := quartic (across (by decide) h)

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
