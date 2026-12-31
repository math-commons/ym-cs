import ParitySignSum
import ParityCrossSlots
import LinearWhitening
/-!
# Bounded polarizations of a colour-diagonal noise matrix
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)

def inject (c : Axis) (u : ι → ℝ) : Noise :=
  WithLp.toLp 2 fun i => u i • unitAxis c

omit [Fintype ι] in
lemma inject_norm (c : Axis) (u : ι → ℝ) (i : ι) :
    ‖inject c u i‖ = |u i| := by
  change ‖u i • unitAxis c‖ = _
  rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs]

lemma inject_inner (c : Axis) (u : ι → ℝ) (z : Noise) :
    ⟪inject c u,z⟫ = ∑ i, u i * z i c := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  change ⟪u i • unitAxis c,z i⟫ = _
  rw [real_inner_smul_left,Torus.WilsonLoop.Marked.Ball.unpack]
  simp [unitAxis,PiLp.single_apply]

def phase (K : ι → ι → ℝ) (z : Noise) :=
  ∑ i, ∑ c : Axis, ∑ j, z i c * z j c * K i j

theorem phase_eq (K : ι → ι → ℝ) (z : Noise) :
    count ι * phase K z =
    ∑ w : Axis × (ι → Bool), ⟪inject w.1 (act K w.2),z⟫ * ⟪inject w.1 (sign w.2),z⟫ := by
  rw [phase,sum_comm,mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  simp_rw [inject_inner]
  exact (representation K (fun i => z i c) (fun i => z i c)).symm

#print axioms inject_norm
#print axioms inject_inner
#print axioms phase_eq
end Signs
end YMCS.Curvature.Block.Matching
end
