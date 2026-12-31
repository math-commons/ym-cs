import ParityCarryBare
/-!
# Initial prices on all future stationary intervals of the clover pair
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost
variable {β a d z ρ : ℝ} {k : ℤ} {p : Setup l τ k} (r : Rule p)
  (m : ℕ+) (e : Label) (x : Site N)

lemma bare_rated (p : Setup l τ k) (ha : 0 < a) (hb : 0 < β) (hd : 0 < d) :
    Rated p x (field a β k m d e x) (size p a β d) := by
  have h := size_pos p ha hb hd
  refine ⟨offset a β k m d e,size p a β d • input p e x β,?_,fun u b t => ?_⟩
  · rw [scaleCost,abs_of_pos h]
    refine mul_le_of_le_one_right h.le ((field_price p e x hb).trans ?_)
    have t : 1 ≤ Real.exp 8 := Real.one_le_exp_iff.mpr (by norm_num)
    exact (div_le_one (by positivity)).mpr (by linarith)
  change Evaluation.test _ _ = _
  rw [map_smul]
  change size p a β d • evaluate _ _ = _
  rw [field_read p m e x ha hb hd u b t,Complex.real_smul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]

lemma start_price (ha : 0 < a) (hb : 0 < β) (hd : 0 < d) (scale : d/a = z*β)
    (pay : r.B * factor p ≤ r.D) :
    r.B * size p a β d ≤ r.leaf z β := by
  have y := mul_pos (factor_pos p) hb
  have q := r.reserve_pos
  have u := r.size
  rw [Rule.leaf,Carry.units,← scale,size]
  calc
    _ = r.B*factor p * (β*(d/a)^3) := by ring
    _ ≤ r.D * (β*(d/a)^3) := mul_le_mul_of_nonneg_right pay (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

lemma empty_run (X : Locations 2) (Y : Field N → ℝ) (hz : 0 < z) (h : r.threshold ≤ β) :
    Runs p r.a Y β X 0 (fun _ => 0) (r.bond z β) := by
  constructor
  intro M T n _ _
  have := r.bond_pos hz h
  refine ⟨0,0,?_,fun u b q => ?_⟩
  · rw [zeroCost]
    positivity
  simp

def origin {r : Rule p} {X : Locations 2} {z : ℝ} (a d : ℝ) (m : ℕ+)
    (E : Fin 2 → Label) (f : Frame r X z) :=
  f.state.ψ = (fun _ => 0) ∧
    ∀ i, f.state.φ i = field a f.scale k m d (E i) (address f.grid X i)

lemma constant_run {X : Locations 2} {T : Field N → ℝ} {f : Field N → ℂ}
    (i : Fin 2) (q : ∀ U V, (f U).im = (f V).im) (b : ℝ) (hb : 0 < b) :
    Runs p r.a T β X i (oddPart f) b := by
  constructor
  intro M V n _ _
  refine ⟨oddPart f 1,0,?_,fun u h t => ?_⟩
  · rw [zeroCost]
    positivity
  simp only [Function.comp_apply,oddPart,q (V _) 1]
  simp

theorem prepare (X : Locations 2) (E : Fin 2 → Label)
    (Y : Field (cube m) → ℝ) (ha : 0 < a) (hd : 0 < d) (hz : 0 < z)
    (h : r.threshold ≤ β) (scale : d/a = z*β) (pay : r.B * factor p ≤ r.D)
    (hρ : 0 < ρ) :
    ∃ v : Carry.State r X z Y β,
      v.observable = (fun U => ∏ i, field a β k m d (E i) (address _ X i) U) ∧
      Front ρ (Laws.start (cube m) β k) v ∧ OddState v ∧ origin a d m E v.frame := by
  have hb := r.floor.trans_le (r.threshold_floor.trans h)
  let φ i := field a β k m d (E i) (address (cube m) X i)
  have reg : regularMarks φ := fun i => valid m _ _
  have run (i : Fin 2) : Runs p r.a Y β X i (φ i) (r.leaf z β) :=
    Runs.weaken (Carry.inject r.four (size_pos p ha hb hd).le
      ((reg i).2.orbits p) (bare_rated m (E i) _ p ha hb hd)) (start_price r ha hb hd scale pay)
  refine ⟨⟨φ,fun _ => 0,reg,⟨bounded_scalar _ _,fun _ _ => rfl⟩,rfl,run,
    empty_run r X Y hz h,fun i => span_bound m _ _ ha hb hd scale r,
    ⟨measurable_const,fun _ => ?_⟩⟩,?_,?_,?_,⟨rfl,fun _ => rfl⟩⟩
  · exact (norm_zero.trans_le (mul_pos r.mixedCap_pos (units_pos hz hb)).le)
  · funext U
    rw [Fin.prod_univ_two]
    exact zero_add _
  · intro i
    have t := probe_zero (k:=k) (a:=a) (d:=d) m (E i) (address _ X i) hb
    have := r.front_pos hρ
    exact ((congrArg norm t).trans (norm_zero)).trans_le (by positivity)
  constructor
  · intro i
    refine constant_run r i ?_ _ (r.oddLeaf_pos hz hb)
    change ∀ U V, (φ i U).im = (φ i V).im
    intro U V
    simp only [φ,field,Q,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,Complex.div_im,Complex.sub_im,Y_im,mul_zero]
  exact constant_run r 0 (fun _ _ => rfl) _ (r.oddBond_pos hz hb)

#print axioms bare_rated
#print axioms prepare
end YMCS.Torus.ParityClover.Bare
end
