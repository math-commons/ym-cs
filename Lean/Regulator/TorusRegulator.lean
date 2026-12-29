import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open MeasureTheory Matrix
noncomputable section
namespace YMCS.Torus
abbrev Color := Fin 2
abbrev SU := Matrix.specialUnitaryGroup Color ℂ

/-! Actual compact link space for the canonical three-dimensional
regulator. The Haar measure, seams and the signed determinant are fixed
here, so a statement about convergence can refer to concrete integrals. -/

instance : IsTopologicalGroup SU where
  continuous_inv := by
    exact continuous_subtype_val.star.subtype_mk (fun x : SU => x⁻¹.property)

instance : MeasurableSpace SU := borel SU
instance : BorelSpace SU := ⟨rfl⟩

lemma entry_le {A : Matrix Color Color ℂ} (h : A ∈ SU) (i j : Color) :
    ‖A i j‖ ≤ 1 := by
  have e := mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp h).1
  have f := congrArg Complex.re (congrFun (congrFun e i) i)
  simp only [mul_apply, star_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, one_apply_eq, Complex.one_re] at f
  have g := Finset.single_le_sum (f := fun k => Complex.normSq (A i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  rw [f, Complex.normSq_eq_norm_sq] at g
  nlinarith [norm_nonneg (A i j)]

lemma su_compact : IsCompact (SU : Set (Matrix Color Color ℂ)) := by
  have h : IsClosed (SU : Set (Matrix Color Color ℂ)) := by
    have e : (SU : Set (Matrix Color Color ℂ)) =
        {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A
      exact mem_specialUnitaryGroup_iff.trans (and_congr_left' mem_unitaryGroup_iff)
    rw [e]
    exact (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have b : IsCompact {A : Color → Color → ℂ | ∀ i j,
      A i j ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite (fun i => isCompact_pi_infinite
      (fun j => isCompact_closedBall (0 : ℂ) 1))
  refine b.of_isClosed_subset h ?_
  intro A ha i j
  simpa [Metric.mem_closedBall] using entry_le ha i j

instance : CompactSpace SU := isCompact_iff_compactSpace.mp su_compact

def whole : TopologicalSpace.PositiveCompacts SU :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def haar : Measure SU := Measure.haarMeasure whole

instance : IsProbabilityMeasure haar where
  measure_univ := Measure.haarMeasure_self (K₀ := whole)

instance : haar.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

instance : SecondCountableTopology SU := by
  letI : SecondCountableTopology (Matrix Color Color ℂ) := by
    change SecondCountableTopology (Color → Color → ℂ)
    infer_instance
  exact TopologicalSpace.secondCountableTopology_induced SU (Matrix Color Color ℂ) Subtype.val

abbrev Axis := Fin 3
abbrev Shape := Axis → ℕ+
abbrev Site (N : Shape) := ∀ i : Axis, ZMod (N i).val
abbrev Field (N : Shape) := Site N × Axis → SU
abbrev Spin := Fin 2
abbrev State (N : Shape) := Site N × Color × Spin

def prior (N : Shape) : Measure (Field N) := Measure.pi fun _ => haar

instance (N : Shape) : IsProbabilityMeasure (prior N) := by
  unfold prior
  infer_instance

variable {N : Shape}

def step (x : Site N) (i : Axis) : Site N := x + Pi.single i 1

def face (U : Field N) (x : Site N) (i j : Axis) : SU :=
  U (x,i) * U (step x i,j) * (U (step x j,i))⁻¹ * (U (x,j))⁻¹

/-- One positive orientation per unordered pair, in cyclic order. -/
def energy (U : Field N) : ℝ :=
  ∑ x : Site N, ∑ i : Axis, (1 - (face U x (i+1) (i+2)).val.trace.re / 2)

def seam (x : Site N) (i : Axis) : ℂ :=
  if (x i).val + 1 = (N i).val then -1 else 1

def gamma : Axis → Matrix Spin Spin ℂ
  | 0 => !![0, -Complex.I; Complex.I, 0]
  | 1 => !![0, -1; -1, 0]
  | 2 => !![1, 0; 0, -1]

def shift (U : Field N) (i : Axis) (x y : Site N) (c d : Color) : ℂ :=
  if step x i = y then seam x i * (U (x,i)).val c d else 0

/-- Spin and color entries of the two projected shifts. A sign multiplies
the forward hop on the seam and therefore also its adjoint. -/
def hop (U : Field N) (i : Axis) (a b : State N) : ℂ :=
  ((1 - gamma i) a.2.2 b.2.2 / 2) * shift U i a.1 b.1 a.2.1 b.2.1 +
  ((1 + gamma i) a.2.2 b.2.2 / 2) * star (shift U i b.1 a.1 b.2.1 a.2.1)

def dirac (U : Field N) : Matrix (State N) (State N) ℂ :=
  Matrix.of fun a b =>
    (if a = b then 2 else 0) - ∑ i : Axis, hop U i a b

def determinant (k : ℤ) (U : Field N) : ℂ :=
  (if k < 0 then star (dirac U).det else (dirac U).det) ^ k.natAbs

def gauge (β : ℝ) (U : Field N) := Real.exp (-(β * energy U))

def density (β : ℝ) (k : ℤ) (U : Field N) : ℂ :=
  ↑(gauge β U) * determinant k U

def paired (β : ℝ) (k : ℤ) (U : Field N) : ℝ :=
  gauge β U * ‖determinant k U‖ ^ 2

def Z (N : Shape) (β : ℝ) (k : ℤ) : ℂ :=
  ∫ U, density β k U ∂prior N

theorem face_continuous (x : Site N) (i j : Axis) :
    Continuous (fun U : Field N => face U x i j) := by
  unfold face
  fun_prop

theorem energy_continuous : Continuous (energy (N := N)) := by
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro i _
  exact continuous_const.sub ((Complex.continuous_re.comp
    (face_continuous x (i+1) (i+2)).subtype_val.matrix_trace).div_const _)

theorem shift_continuous (i : Axis) (x y : Site N) (c d : Color) :
    Continuous (fun U : Field N => shift U i x y c d) := by
  unfold shift
  by_cases h : step x i = y
  · simp only [if_pos h]
    exact continuous_const.mul ((continuous_apply _).subtype_val.matrix_elem c d)
  simp only [if_neg h]
  exact continuous_const

theorem dirac_continuous : Continuous (dirac (N := N)) := by
  apply continuous_matrix
  intro a b
  simp only [dirac, of_apply]
  refine continuous_const.sub (continuous_finsetSum _ (fun i _ => ?_))
  exact (continuous_const.mul (shift_continuous _ _ _ _ _)).add
    (continuous_const.mul (shift_continuous _ _ _ _ _).star)

theorem determinant_continuous (k : ℤ) :
    Continuous (determinant (N := N) k) := by
  unfold determinant
  split <;> first | exact dirac_continuous.matrix_det.star.pow _ |
    exact dirac_continuous.matrix_det.pow _

theorem gauge_continuous (β : ℝ) : Continuous (gauge (N := N) β) :=
  Real.continuous_exp.comp (continuous_const.mul energy_continuous).neg

theorem density_continuous (β : ℝ) (k : ℤ) :
    Continuous (density (N := N) β k) :=
  (Complex.continuous_ofReal.comp (gauge_continuous β)).mul (determinant_continuous k)

theorem density_integrable (β : ℝ) (k : ℤ) : Integrable (density β k) (prior N) :=
  (density_continuous β k).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem gauge_integrable (β : ℝ) : Integrable (gauge β) (prior N) :=
  (gauge_continuous β).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem paired_integrable (β : ℝ) (k : ℤ) : Integrable (paired β k) (prior N) :=
  ((gauge_continuous β).mul ((determinant_continuous k).norm.pow 2)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem gauge_pos (β : ℝ) (U : Field N) : 0 < gauge β U := Real.exp_pos _

theorem paired_nonneg (β : ℝ) (k : ℤ) (U : Field N) : 0 ≤ paired β k U :=
  mul_nonneg (gauge_pos _ _).le (sq_nonneg _)

/-- The comparison holds on all configurations, including determinant zeros. -/
theorem bare (β : ℝ) (k : ℤ) (U : Field N) :
    ‖density β k U‖ ^ 2 = gauge β U * paired β k U := by
  rw [density,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gauge_pos _ _),paired]
  ring

theorem reversal (β : ℝ) (k : ℤ) (U : Field N) :
    density β (-k) U = star (density β k U) := by
  simp only [density,determinant,Int.natAbs_neg,star_mul',star_pow,Complex.star_def,
    Complex.conj_ofReal]
  rcases lt_trichotomy k 0 with h | h | h
  · simp [h,not_lt_of_ge h.le]
  · simp [h]
  · simp [h,not_lt_of_ge h.le]

theorem Z_reversal (N : Shape) (β : ℝ) (k : ℤ) :
    Z N β (-k) = star (Z N β k) := by
  unfold Z
  simp_rw [reversal β k,Complex.star_def]
  exact integral_conj

lemma quadratic {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (major : ∀ r : ℝ, 2*r*b ≤ r^2*a + c) : b^2 ≤ a*c := by
  rcases ha.eq_or_lt with h|h
  · subst a
    rcases hb.eq_or_lt with h|h
    · simp [← h]
    have e := major ((c+1)/(2*b))
    field_simp at e
    linarith
  have e := major (b/a)
  field_simp at e
  linarith

/-- Integrate out all previous variables against the very same positive
kernel. Its mass and its density need not be bounded uniformly in depth. -/
theorem common_kernel (β : ℝ) (k : ℤ) (μ : Measure (Field N)) [IsFiniteMeasure μ] :
    ‖∫ U, density β k U ∂μ‖^2 ≤
      (∫ U, gauge β U ∂μ) * (∫ U, paired β k U ∂μ) := by
  have ig : Integrable (gauge β) μ :=
    (gauge_continuous β).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ip : Integrable (paired β k) μ :=
    ((gauge_continuous β).mul ((determinant_continuous k).norm.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have ia : Integrable (density β k) μ :=
    (density_continuous β k).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_integral_le_integral_norm (density β k) (μ := μ)) 2).trans ?_
  refine quadratic (integral_nonneg (fun U => (gauge_pos _ U).le))
    (integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro r
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (ig.const_mul _) ip]
  apply integral_mono (ia.norm.const_mul _) ((ig.const_mul _).add ip)
  intro U
  simp only [density,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (gauge_pos β U),Pi.add_apply,paired]
  linarith [mul_nonneg (gauge_pos β U).le (sq_nonneg (r-‖determinant k U‖))]

end YMCS.Torus
end
