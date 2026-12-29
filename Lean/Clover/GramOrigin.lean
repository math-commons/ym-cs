import GramLedger
/-!
# An exactly invariant real site expansion at every nonnegative initial level
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison YMCS.SeriesGradient
noncomputable section
variable {l : ℕ+} {M : Shape} {r ρ t J m H d δ τ β K : ℝ}
  {G : Dens M} {w : Ledger} {A Q : Field M → ℝ} {I : Laws M} {k : ℕ}


open WilsonFree.Gram
variable {C q b : ℝ} (d₀ : Allowed r ρ C q)
  {T : Axis → Series Axis} (recipe : ScoreRows.Recipe ρ b T)

def priceLedger (d₀ : Allowed r ρ C q) (b : ℝ) (hb : 0 < b) : Ledger :=
  ⟨b,hb,r,d₀.pos,2*rateCost C q,mul_nonneg (by norm_num) (rate_nonneg d₀)⟩

def originAngles (ρ b : ℝ) (u : AngleSlot M → ℝ) : Space M :=
  fun e i => args ρ b u (e,i)

include recipe in
lemma angle_read (v : AngleSlot M → ℝ) (hv : Propagation.Box v) :
    WilsonFree.Reads (fermionLetters M T) (unitPoint v hv) (originAngles ρ b v) ∧
      WilsonFree.chart ρ (originAngles ρ b v) = lift (atField b v) := by
  obtain ⟨a,z,e⟩ := Propagation.input_read recipe v hv
  exact ⟨⟨fun i j => a (i,j),fun i j => z (i,j)⟩,e⟩

include d₀ recipe in
theorem real_initial (hb : 0 < b) (k : ℕ) (M : Shape) (β : ℝ) :
    Modulus ((priceLedger d₀ b hb).times k) 0
      (fun U => β * Torus.energy U) (Laws.start M β k) := by
  let S := fermionLetters M T
  have paid : WilsonFree.Fits (fineMark M) d₀.pos.le S 1 :=
    fun e i => input_rows d₀.pos.le recipe (e,i)
  refine ⟨Real.log (scalar M k),localPart k ρ S,local_price d₀ paid k,?_,?_⟩
  · intro v u hv hu g e i
    obtain ⟨a,x⟩ := angle_read recipe v hv
    obtain ⟨b₁,y⟩ := angle_read recipe u hu
    have pair := invariant d₀ paid (WilsonFree.unit_real u hu) (WilsonFree.unit_real v hv)
      b₁ a g (by rw [x,y]; exact e) i
    rw [eval_eq _ _ hv,eval_eq _ _ hu,localPart,map_smul,map_smul,pair,add_zero]
  intro v hv
  obtain ⟨a,x⟩ := angle_read recipe v hv
  have z := modulus d₀ paid k (WilsonFree.unit_real v hv) a
  rw [x] at z
  change ‖Torus.density β k (lift (atField b v))‖ = Real.exp (Real.log (scalar M k) +
    (YMCS.SeriesGradient.total (localPart k ρ S) v).re - β * Torus.energy (lift (atField b v)))
  simp only [Torus.density,Torus.gauge,norm_mul,z,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),YMCS.SeriesGradient.total,eval_eq _ _ hv]
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log (scalar_pos M k)]
  ring

theorem joint_origin : ∃ w : Ledger, ∀ (k : ℕ) (M : Shape) (β : ℝ),
    JointLog (w.times k) 0 (fun U => β * Torus.energy U) (Laws.start M β k) := by
  obtain ⟨x,hx⟩ := level_origin
  obtain ⟨r,ρ,C,q,d⟩ := exists_disk
  obtain ⟨b,hb,T,recipe⟩ := ScoreRows.recipe d.rad
  let y := priceLedger d b hb
  refine ⟨x.meet y,fun k N β => ?_⟩
  obtain ⟨a,e⟩ := x.common y k
  exact ⟨(hx k N β).restrict a,(real_initial d recipe hb k N β).restrict e le_rfl⟩

#print axioms real_initial
#print axioms joint_origin

end
end YMCS.Torus.Vacuum.Slice.Continuation
