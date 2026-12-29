import MixedTaylor
/-! Ordered Taylor tensors in the original absolute series, anchored at one
of their own slots. Repetitions among the directions are allowed. -/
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

variable {p : ℕ}

def root (x : Site N) (i k : Axis) (b : ListOf N p) : ListOf N (p+1) :=
  Fin.cons ((x,i),k) b

@[simp] lemma root_zero (x : Site N) (i k : Axis) (b : ListOf N p) :
    root x i k b 0 = ((x,i),k) := rfl
@[simp] lemma root_succ (x : Site N) (i k : Axis) (b : ListOf N p) (j : Fin p) :
    root x i k b j.succ = b j := rfl

lemma group (p : ℕ) {E : Type} [AddCommMonoid E] (v : ListOf N (p+1) → E) :
    ∑ x, ∑ i, ∑ k, ∑ b, v (root x i k b) = ∑ z, v z := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (p+1) => AngleSlot N))]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

def piece (β : ℝ) (F : Field N → ℝ) (b : ListOf N p) : OutputSeries N :=
  (derivative β F b / (p.factorial : ℝ)) • ∏ i, letter (b i) 1

def polynomial (p : ℕ) (β : ℝ) (F : Field N → ℝ) : Dens N :=
  fun x => ∑ i, ∑ k, ∑ b : ListOf N p, piece β F (root x i k b)

lemma read (β : ℝ) (F : Field N → ℝ) (u : Vars N) (hu : Box u) (b : ListOf N p) :
    evaluate (unitPoint u hu) (piece β F b) =
      ↑(derivative β F b / (p.factorial : ℝ) * ∏ i, u (b i)) := by
  rw [piece,map_smul,map_prod,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_prod]
  simp only [letter_eval,mul_one]

lemma total_value (p : ℕ) (β : ℝ) (F : Field N → ℝ) (u : Vars N) (hu : Box u) :
    SeriesGradient.total (polynomial p β F) u = diag β F u (p+1) := by
  simp only [SeriesGradient.total,polynomial,eval_eq _ _ hu,map_sum]
  rw [group p (fun z => evaluate (unitPoint u hu) (piece β F z)),ordered]
  simp only [read _ _ _ hu, Complex.ofReal_sum]

lemma exact_degree (old : Solved τ N β C F) (p : ℕ) :
    MatchesDegree (p+1) β F (polynomial p β F) := by
  intro u hu
  refine ⟨_,expansion old u, fun s hs => ?_⟩
  rw [total_value _ _ _ _ (Degrees.inside u hu hs),diag,diag]
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => s) (fun _ => u)]
  rw [prod_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_div_assoc,
    Complex.ofReal_mul,Complex.ofReal_pow]

def shape (b : ListOf N p) : AngleSlot N →₀ ℕ := ∑ i, Finsupp.single (b i) 1

lemma one_atom (b : ListOf N p) (s : Finset (Fin p)) :
    ∏ i ∈ s, letter (b i) 1 = atom (∑ i ∈ s, Finsupp.single (b i) 1) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty,atom,← AddMonoidAlgebra.one_def, UniformSpace.Completion.coe_one]
  | insert i s h ih =>
    rw [prod_insert h,sum_insert h,ih,letter,atom_mul,one_mul]

lemma in_list (b : ListOf N p) {z : AngleSlot N} (hz : z ∈ (shape b).support) :
    ∃ i, b i = z := by
  by_contra! e
  apply Finsupp.mem_support_iff.mp hz
  simp [shape,Finsupp.finsetSum_apply,e]

def diameter (b : ListOf N p) := univ.sup fun i => univ.sup fun j =>
  univ.sup fun a => (Ward.Path.offset (b i).1.1 (b j).1.1 a).natAbs

lemma axis_bound (b : ListOf N p) (i j : Fin p) (a : Axis) :
    (Ward.Path.offset (b i).1.1 (b j).1.1 a).natAbs ≤ diameter b := by
  refine le_trans ?_ (le_sup (s := univ) (f := fun i => univ.sup fun j =>
    univ.sup fun a => (Ward.Path.offset (b i).1.1 (b j).1.1 a).natAbs) (mem_univ i))
  refine le_trans ?_ (le_sup (s := univ) (f := fun j =>
    univ.sup fun a => (Ward.Path.offset (b i).1.1 (b j).1.1 a).natAbs) (mem_univ j))
  exact le_sup (s := univ) (f := fun a =>
    (Ward.Path.offset (b i).1.1 (b j).1.1 a).natAbs) (mem_univ a)

lemma separation (b : ListOf N p) (i j : Fin p) :
    dist (fineMark N (b i)) (fineMark N (b j)) ≤ 3 * (diameter b : ℝ) := by
  change |(1:ℝ)| * Ward.Path.length _ _ ≤ _
  rw [abs_one,one_mul]
  calc
    _ ≤ ∑ _ : Axis, (diameter b : ℝ) :=
      sum_le_sum fun a _ => Nat.cast_le.mpr (axis_bound b j i a)
    _ = _ := by simp [Axis]

lemma weighted {r : ℝ} (hr : 0 ≤ r) (β : ℝ) (F : Field N → ℝ)
    (b : ListOf N (p+1)) :
    cost (w (fineMark N) hr {fineMark N (b 0)}) (piece β F b) ≤
      |derivative β F b| / ((p+1).factorial : ℝ) * Real.exp (r * (3 * diameter b)) := by
  rw [piece,scaleCost,abs_div,abs_of_nonneg (show 0 ≤ ((p+1).factorial:ℝ) by positivity),one_atom,atomCost,norm_one,mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hr
  let V := ({fineMark N (b 0)} : Set _) ∪ fineMark N '' ((shape b).support : Set _)
  have h : ∀ y ∈ V, ∃ i, fineMark N (b i) = y := by
    rintro y (hy|⟨z,hz,rfl⟩)
    · exact ⟨0,(Set.mem_singleton_iff.mp hy).symm⟩
    obtain ⟨i,rfl⟩ := in_list b hz
    exact ⟨i,rfl⟩
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro u hu v hv
  obtain ⟨i,rfl⟩ := h u hu
  obtain ⟨j,rfl⟩ := h v hv
  exact separation _ _ _

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
