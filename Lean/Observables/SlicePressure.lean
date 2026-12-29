import CrossLocalRate

/-!
# Only the linear Wilson bound remains for lattice-unit factorization

The previously proved cost of the positive pair is small on the row
scale. No stopping-cube comparison is needed as an extra hypothesis.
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
open Torus.Vacuum.Comparison Shell.MarkFlow
open Real

variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period} {v : α → ℝ}
variable {b : ℝ} {k : ℤ} {o : Mesh 1}

lemma exact_price (o : Mesh 1) (k : ℤ) :
    partitionRatioSq o.sides (beta 1 o.a) k = exp (2*logPrice o k) := by
  have a : (initLaw o k).positive := Laws.actual_positive _ _ _
  have z := norm_pos_iff.mpr (grid_nz k o)
  rw [two_mul,exp_add,logPrice,exp_log (div_pos (Laws.reference_pos a) z),← sq,div_pow,
    Laws.reference,sq_sqrt (mul_pos a.1 a.2).le,mul_comm]
  rfl

lemma spreading_area (h : L ∈ sizes) (a : Tendsto w H (approach thermalNode L)) :
    Tendsto (fun i => (w i).a * rowArea (w i)) H atTop := by
  have q := tendsto_pi_nhds.mp (tendsto_comap_iff.mp a).snd_nhds 0
  have l := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (line_length_grows h a)
  have d := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (side_grows h a 1)
  apply (q.pos_mul_atTop (h 0) (d.atTop_mul_atTop₀ l)).congr
  intro i
  change ((w i).a * ((w i).sides 0).val) *
    (((w i).sides 1).val * (lineLength (w i) : ℝ)) = _
  unfold rowArea rowCount
  ring

theorem small_ratio (k : ℤ) (h : L ∈ sizes) (a : Tendsto w H (approach thermalNode L)) :
    SmallRatio k H w := by
  obtain ⟨C,_,z⟩ := log_cost k (show L ∘ cyc ∈ sizes from fun i => h (cyc i))
  intro ε p
  have v := (spreading_area h a).const_mul_atTop p
  filter_upwards [(rotation_mesh a).eventually z,v.eventually (eventually_ge_atTop (8*C))] with i q t
  change partitionRatioSq (rotateGrid (w i)).sides (beta 1 (rotateGrid (w i)).a) k ≤ _
  rw [exact_price,exp_le_exp]
  refine (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  change 2 * (C * (4 / ((w i).a * 1))) ≤ _
  have d := (w i).pos
  rw [mul_one,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ d]
  linarith

/-- All exponents on the right use the pure Wilson probability only. -/
def LinearTest (b : ℝ) (H : Filter α) (v : α → ℝ) :=
  ∀ {w : α → Mesh 1} {L : Period}, AtSpacing v w → L ∈ sizes →
    Tendsto w H (approach thermalNode L) → SmallLinear b H w

theorem pressure_iff_linear (k : ℤ) (b : ℝ) (H : Filter α) (v : α → ℝ) :
    PressureTest k b H v ↔ LinearTest b H v := by
  constructor
  · exact fun a _ _ f h t => (a f h t).2
  exact fun a _ _ f h t => ⟨small_ratio k h t,a f h t⟩

theorem all_levels (a : LinearTest b H v) (k : ℤ) : Collapse k H v :=
  collapse_of_pressure ((pressure_iff_linear k b H v).mpr a)

theorem factorizes {n : ℕ} {X : Samples n} {x : Marks w n}
    (a : LinearTest b H v) (k : ℤ) (f : AtSpacing v w) (h : X ∈ separated n)
    (t : x.Approaches H X) (P : Fin n → Label) :
    Tendsto (fun u => plainY k P (x.obs u)) H (𝓝 (∏ i, bareMean b (P i))) :=
  bare_factorization ((pressure_iff_linear k b H v).mpr a) f h t P

/-- Per sampled site it is enough to pay a quadratic cost plus any vanishing error.
The small parameter is fixed before taking the cutoff limit. -/
def Quadratic (b : ℝ) (H : Filter α) (v : α → ℝ) :=
  ∀ {w : α → Mesh 1} {L : Period}, AtSpacing v w → L ∈ sizes →
    Tendsto w H (approach thermalNode L) →
    ∃ (C τ : ℝ) (e : α → ℝ), 0 < C ∧ 0 < τ ∧ Tendsto e H (𝓝 0) ∧
      ∀ t, 0 < t → t ≤ τ → ∀ᶠ u in H, ∀ σ,
        linearBill (w u) b t σ ≤ exp ((C*t^2 + e u) * rowArea (w u))

theorem Quadratic.linear (q : Quadratic b H v) : LinearTest b H v := by
  intro w L f h a ε l
  obtain ⟨C,τ,e,p,d,m,g⟩ := q f h a
  let t := min τ (ε/(2*C))
  have j : 0 < t := by unfold t; positivity
  have r : t*(2*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨t,j,?_⟩
  filter_upwards [g t j (min_le_left _ _),m.eventually (gt_mem_nhds
    (show 0 < t*ε/2 by positivity)),rows_fit h a] with u s y z
  intro σ
  refine (s σ).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (row_count_pos _ z.2).le))
  change e u < t*ε/2 at y
  nlinarith [mul_le_mul_of_nonneg_left r j.le]

theorem Quadratic.every_level (q : Quadratic b H v) (k : ℤ) : PressureTest k b H v :=
  (pressure_iff_linear k b H v).mpr q.linear

theorem Quadratic.cube (q : Quadratic b (𝓝[>] (0:ℝ)) (fun a => (meshFor a).a))
    (k : ℤ) : CubePressure k b :=
  q.every_level k

#print axioms exact_price
#print axioms spreading_area
#print axioms small_ratio
#print axioms pressure_iff_linear
#print axioms all_levels
#print axioms factorizes
#print axioms Quadratic.linear
#print axioms Quadratic.every_level
#print axioms Quadratic.cube

end YMCS.Marked.XJ.Match.Cross.Gram.Board
