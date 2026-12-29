import WilsonVariation
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

/-! Realization of every triple of real angular velocities by a smooth
germ in compact links. The expression away from the germ is only used
to define a total map into SU(2). -/

def algebra (a : Axis → ℝ) : Block :=
  !![Complex.I * a 0, (a 1:ℂ) + Complex.I * a 2;
    -(a 1:ℂ) + Complex.I * a 2, -Complex.I * a 0]

lemma trace_algebra (a : Axis → ℝ) : (algebra a).trace = 0 := by
  simp [algebra,trace_fin_two]

lemma color_algebra (a : Axis → ℝ) (i : Axis) : color (algebra a) i = a i := by
  fin_cases i <;>
    simp [color,algebra,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

def line (a : Axis → ℝ) (t : ℝ) : Block := 1 + (t:ℂ) • algebra a

lemma quaternion_line (a : Axis → ℝ) (t : ℝ) : QuaternionForm (line a t) := by
  constructor <;> simp [line,algebra,one_apply]
  ring

lemma line_jet (a : Axis → ℝ) : Jet (line a) (algebra a) := by
  refine ⟨by simp [line],fun i j => ?_⟩
  simpa only [line,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_one,
    one_mul,id_eq] using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const
      (algebra a i j)).const_add ((1:Block) i j))

def curve (a : Axis → ℝ) (t : ℝ) : SU :=
  ⟨Prediction.choose (line a t) (1:SU).val, normalize_mem (quaternion_line a t) 1⟩

theorem curve_jet (a : Axis → ℝ) : Jet (fun t => (curve a t).val) (algebra a) :=
  Prediction.normalize (line_jet a) (trace_algebra a) (fun _ => (1:SU).val)

def axes (u : Axis → Cells.Angle M) (e : Site M × Axis) :=
  fun i => (u i e.1 e.2).re

def velocity (u : Axis → Cells.Angle M) : Tangent M :=
  fun e => algebra (axes u e)

def chart (u : Axis → Cells.Angle M) (t : ℝ) : Field M :=
  fun e => curve (axes u e) t

theorem chart_jet (u : Axis → Cells.Angle M) : atIdentity (chart u) (velocity u) :=
  fun _ => curve_jet _

lemma chart_colors {u : Axis → Cells.Angle M} (hr : ∀ i, Schur.RealField (u i)) (c : Axis) :
    components (velocity u) c = u c := by
  funext x i
  rw [components,velocity,color_algebra]
  exact congrFun (congrFun (hr c) x) i

theorem tangent_eq_zero {g : ℝ → SU} {v : Block}
    (h : Jet (fun t => (g t).val) v) (hz : ∀ i, color v i = 0) : v = 0 := by
  have a := hz 0
  have b := hz 1
  have c := hz 2
  simp [color,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide] at a b c
  have e : v 0 0 = 0 := Complex.ext (real_zero h) a
  have f : v 0 1 = 0 := Complex.ext b c
  obtain ⟨g₁,g₂⟩ := tangent_quaternion h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g₁,g₂,e,f]

end
end YMCS.Torus.Vacuum
