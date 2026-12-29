import CrossSource

/-!
# Replacing the absolute values by prescribed signs

There is one bit per line, independent of the line length. The error in
logarithmic pressure per sampled site is at most log 2 over that length.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist
variable {N : Shape} {β : ℝ} {k : ℤ} {d : ℕ}
variable {e : (N 2).val = d+1} {F G : Field N → ℝ}

variable {l : ℕ} {s : Fin l → ℤ} {o : Mesh 1} {b t : ℝ}

abbrev RowIndex (N : Shape) := ZMod (N 2).val × ZMod (N 0).val
abbrev RowSigns (N : Shape) := RowIndex N → Bool

def atRow (U : Field N) (i : RowIndex N) :=
  slide (rowStart N i.2) (slide (moveLayer N i.1) U)

def rowData (β b : ℝ) (s : Fin l → ℤ) (U : Field N) (i : RowIndex N) :=
  deviation b s (inPlane β (atRow U i))

def chooseSign (b : Bool) : ℝ := if b then 1 else -1

def prescribed (β b t : ℝ) (s : Fin l → ℤ) (σ : RowSigns N) (U : Field N) :=
  t*l * ∑ i, chooseSign (σ i) * rowData β b s U i

lemma row_data_cont (β b : ℝ) (s : Fin l → ℤ) (i : RowIndex N) :
    Continuous (fun U => rowData β b s U i) :=
  (deviation_cont ..).comp ((in_plane_cont _ _).comp (continuous_pi fun _ => continuous_apply _))

lemma prescribed_cont (β b t : ℝ) (s : Fin l → ℤ) (σ : RowSigns N) :
    Continuous (prescribed β b t s σ) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (row_data_cont ..))

lemma plane_sum_rows (β b t : ℝ) (s : Fin l → ℤ) (U : Field N) :
    planeSum (rows β b t s) U = t*l * ∑ i, |rowData β b s U i| := by
  unfold planeSum rows
  rw [← mul_sum,Fintype.sum_prod_type]
  rfl

lemma some_signs (β b t : ℝ) (s : Fin l → ℤ) (U : Field N) :
    ∃ σ : RowSigns N, planeSum (rows β b t s) U = prescribed β b t s σ U := by
  refine ⟨fun i => decide (0 ≤ rowData β b s U i),?_⟩
  rw [plane_sum_rows,prescribed]
  apply congrArg (fun r : ℝ => t*l*r)
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ rowData β b s U i
  · simp [chooseSign,h,abs_of_nonneg h]
  simp [chooseSign,h,abs_of_neg (lt_of_not_ge h)]

theorem sign_domination (N : Shape) (β b t : ℝ) (s : Fin l → ℤ) :
    wilsonTilt (N:=N) β (planeSum (rows β b t s)) ≤
      ∑ σ : RowSigns N, wilsonTilt β (prescribed β b t s σ) := by
  let A := fun (σ : RowSigns N) U => Real.exp (prescribed β b t s σ U) ^ 2
  have a (σ) : Continuous (A σ) := (prescribed_cont ..).rexp.pow _
  simp only [wilsonTilt,wilsonBill,← sum_div]
  apply div_le_div_of_nonneg_right _ (Conditional.norm_pos N β).le
  have v := (plane_sum_cont (rows_cont N β b t s)).rexp.pow 2
  have h (σ : RowSigns N) (_ : σ ∈ univ) :
      Integrable (fun U => Torus.gauge β U * A σ U) (prior N) := bill_int _ (a σ)
  rw [← integral_finsetSum _ h]
  refine integral_mono (bill_int _ v) (integrable_finsetSum _ h) fun U => ?_
  obtain ⟨σ,w⟩ := some_signs β b t s U
  change Torus.gauge β U * Real.exp (planeSum (rows β b t s) U) ^ 2 ≤ _
  rw [w]
  exact single_le_sum (f:=fun z => Torus.gauge β U * A z U)
    (fun _ _ => mul_nonneg (gauge_pos _ _).le (sq_nonneg _)) (mem_univ σ)

abbrev SignBoard (o : Mesh 1) := RowSigns (o.sides ∘ cyc)

def linearBill (o : Mesh 1) (b t : ℝ) (σ : SignBoard o) :=
  wilsonTilt (beta 1 o.a) (prescribed (beta 1 o.a) b t (evenTick (lineLength o)) σ)

theorem source_sum (o : Mesh 1) (b t : ℝ) :
    rowSource b t o ≤ ∑ σ : SignBoard o, linearBill o b t σ :=
  sign_domination _ _ _ _ _

lemma sign_count (o : Mesh 1) :
    Fintype.card (SignBoard o) = 2 ^ ((o.sides 0).val * (o.sides 1).val) := by
  unfold SignBoard RowSigns RowIndex
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,ZMod.card,ZMod.card]
  rfl

lemma sign_entropy (o : Mesh 1) {r : ℝ} (d : 1 ≤ r * lineLength o) :
    (Fintype.card (SignBoard o) : ℝ) ≤ Real.exp (r * rowArea o) := by
  let n := (o.sides 0).val * (o.sides 1).val
  have e : r * rowArea o = (n:ℝ) * (r * lineLength o) := by
    unfold rowArea rowCount n
    push_cast
    ring
  rw [sign_count,e,Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (r * lineLength o)]) _

lemma fixed_sign_bound {r : ℝ} (d : 1 ≤ r * lineLength o)
    (c : ∀ σ, linearBill o b t σ ≤ Real.exp (r * rowArea o)) :
    rowSource b t o ≤ Real.exp (2 * r * rowArea o) := by
  refine (source_sum _ _ _).trans ((sum_le_sum (fun i _ => c i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc,two_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (sign_entropy _ d) (Real.exp_pos _).le

variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period} {v : α → ℝ}

lemma line_length_grows (h : L ∈ sizes) (a : Tendsto w H (approach thermalNode L)) :
    Tendsto (fun u => lineLength (w u)) H atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [(side_grows h a 2).eventually (eventually_ge_atTop (16*n))] with u c
  unfold lineLength middle
  omega

def SmallRatio (k : ℤ) (H : Filter α) (w : α → Mesh 1) :=
  ∀ r : ℝ, 0 < r → ∀ᶠ u in H, ratioBill k (w u) ≤ Real.exp (r * rowArea (w u))

def SmallLinear (b : ℝ) (H : Filter α) (w : α → Mesh 1) :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ᶠ u in H, ∀ σ : SignBoard (w u),
    linearBill (w u) b t σ ≤ Real.exp (t * ε * rowArea (w u))

theorem sources_of_linear (h : L ∈ sizes) (a : Tendsto w H (approach thermalNode L))
    (z : SmallRatio k H w) (y : SmallLinear b H w) : SmallSources k b H w := by
  intro ε g
  obtain ⟨t,d,m⟩ := y (ε/2) (by positivity)
  let r := t*(ε/2)
  have p : 0 < r := by unfold r; positivity
  refine ⟨t,d,?_⟩
  have e := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (line_length_grows h a)
  filter_upwards [z (t*ε) (by positivity),m,e.eventually (eventually_ge_atTop (1/r))]
    with u f i l
  have j : 1 ≤ r * lineLength (w u) := (div_le_iff₀' p).mp l
  rw [mul_right_comm t (rowArea (w u)) ε]
  refine ⟨f,(fixed_sign_bound j i).trans_eq ?_⟩
  rw [show 2*r = t*ε by unfold r; ring]

def PressureTest (k : ℤ) (b : ℝ) (H : Filter α) (v : α → ℝ) :=
  ∀ {w : α → Mesh 1} {L : Period}, AtSpacing v w → L ∈ sizes →
    Tendsto w H (approach thermalNode L) → SmallRatio k H w ∧ SmallLinear b H w

theorem sources_of_pressure (z : PressureTest k b H v) : SourceTest k b H v := by
  intro w L f h a
  exact sources_of_linear h a (z f h a).1 (z f h a).2

theorem collapse_of_pressure (z : PressureTest k b H v) : Collapse k H v :=
  collapse_of_sources (sources_of_pressure z)

end YMCS.Marked.XJ.Match.Cross.Gram.Board
