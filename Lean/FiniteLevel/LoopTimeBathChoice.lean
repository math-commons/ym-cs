import LoopTimeBathGap
/-!
# A common diagonal from the scalar thermal hypothesis, independent of contour choices
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

variable {Pred : ℕ → Mesh 1 → Prop}

lemma budget (g : Replicas.Profile l P) (h : Fast (Stress.rect P) z d (pref d) μ)
    (x : 0 < d) (y : 0 < μ) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ᶠ w in BoxControl.fine, timeWeight μ n * bill l n w ≤ B := by
  obtain ⟨B,_,b⟩ := late_uniform h x y
  refine ⟨B+1,?_⟩
  filter_upwards [b,eventually_gt_atTop (0:ℕ)] with n u p
  have k : Tendsto (bill l n) BoxControl.fine (𝓝 (lateCost P n)) :=
    fee_limit g (by omega : 0 < 3*n) (by omega : 0 < 3*n+3)
      (by unfold large;omega : large n = 3*n+3*n+(3*n+3))
  exact (((k.const_mul _).eventually_lt_const (u.trans_lt (lt_add_one _))).mono
    fun _ v => v.le)

lemma select_mesh (h : ∀ᶠ n in atTop, ∀ᶠ w in BoxControl.fine, Pred n w) :
    ∃ W : ℕ → Mesh 1, Tendsto (fun j => (W j).a) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, Pred j (W j) := by
  haveI := BoxControl.fine_live
  obtain ⟨w₀⟩ := nonempty_of_neBot BoxControl.fine
  obtain ⟨k,b⟩ := eventually_atTop.1 h
  have e (n : ℕ) : ∃ w, k ≤ n → Pred n w ∧ w.a ≤ 1/((n:ℝ)+1) := by
    by_cases p : k ≤ n
    · obtain ⟨w,t,q⟩ := ((b n p).and (BoxControl.shrinks.eventually_lt_const
        (by positivity : (0:ℝ) < 1/((n:ℝ)+1)))).exists
      exact ⟨w,fun _ => ⟨t,q.le⟩⟩
    exact ⟨w₀,fun u => (p u).elim⟩
  choose W u using e
  have v := (eventually_ge_atTop k).mono u
  exact ⟨W,squeeze_zero' (Eventually.of_forall fun j => (W j).pos.le)
    (v.mono fun _ a => a.2) tendsto_one_div_add_atTop_nhds_zero_nat,v.mono fun _ a => a.1⟩

theorem prepare (g : Replicas.Profile l P) (h : Fast (Stress.rect P) z d (pref d) μ)
    (x : 0 < d) (y : 0 < μ)
    (u : ∀ᶠ n in atTop, ∀ᶠ w in BoxControl.fine, Pred n w) :
    ∃ W : ℕ → Mesh 1, Prepared atTop l μ id W ∧ ∀ᶠ n in atTop, Pred n (W n) := by
  obtain ⟨B,b⟩ := budget g h x y
  obtain ⟨W,a,e⟩ := select_mesh ((b.and u).mono fun _ p => p.1.and p.2)
  exact ⟨W,⟨tendsto_id,a,⟨B,e.mono fun _ t => t.1⟩⟩,e.mono fun _ t => t.2⟩

theorem scalar_series (s : ThermalBound.Scalar l r) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ W : ℕ → Mesh 1, Prepared atTop l μ id W ∧
      ∀ C : Choices id W, (series id W C).Every l (Grid.HasGap μ) := by
  obtain ⟨_,_,_,μ,g,x,_,y,h⟩ := s
  obtain ⟨W,a,_⟩ := prepare g h x y (Pred:=fun _ _ => True)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial)
  exact ⟨μ,y,W,a,every a y⟩

end Bath

#print axioms Bath.budget
#print axioms Bath.select_mesh
#print axioms Bath.prepare
#print axioms Bath.scalar_series

end YMCS.Torus.WilsonLoop.Time
