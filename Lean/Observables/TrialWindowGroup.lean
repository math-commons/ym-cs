import TrialWindowCriterion
import CutCoordinates

/-!
# Conditional control of small-panel heat mass without spectral projections
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {W : Spectrum (Stress.rect Q)} {o : Mesh S}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {H H' : Strip.Cutoff.Panel} {c δ : ℝ}
variable {T : Tower (spacing L) w₀ g k L 1 1} {U : Tower (spacing L) w₀ g k L 3 3}

open Integrated
open scoped ComplexOrder MatrixOrder
variable {ι D κ : Type} [Fintype ι] [Fintype κ] [AddCommGroup D] [Module ℂ D]
  {π₀ : Slab.V H →ₗ[ℂ] D} {p : ι → ℝ} {G C₀ : ι → Slab.V H → Slab.V H}
  {η h b₀ : ℝ} {cuts : FieldM κ H.J} {E : Matrix H.J H.J ℂ}

lemma effect_cap (w : FormBound H m B) (q : 0 < m) (b : 0 ≤ B)
    (i : E.PosSemidef) (j : (1-E).PosSemidef) (c : E.trace.re ≤ r) :
    (E*H.T^m).trace.re ≤ r*B := by
  have t := coordinate_budget i j c
  have o : Antitone (Strip.Cutoff.raw H) := pad_down (fun _ => (basis H).nn _) (sorted H)
  rw [coordinate_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (t.cost (Fintype.card H.J)) b)
  rw [sum_mul]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (raw_nn _ _) (o (Nat.zero_le n)) m).trans ((form_iff q b).mp w))
    (t.unit n).1

theorem group_cap (w : FormBound H m B) (q : 0 < m) (b : 0 ≤ B)
    (s : PositiveCuts cuts) (e : ∑ x, cuts x = H.T^m)
    (c : GroupCost (probability cuts) (posterior cuts) r ε) :
    0 < (H.T^m).trace.re ∧ (1-ε)*(H.T^m).trace.re ≤ r*B := by
  obtain ⟨E,i,j,k,v⟩ := c.effect s.states s.unit
  have y := s.live
  rw [e] at y
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re,avg_mass s.law s.unit,
    s.mean,e,Integrated.normalize,Matrix.mul_smul,Matrix.trace_smul] at v
  have d : 1-((H.T^m).trace.re)⁻¹ * (E*H.T^m).trace.re ≤ ε := by simpa using v
  refine ⟨y,le_trans ?_ (effect_cap w q b i j k)⟩
  rw [← le_div_iff₀ y,div_eq_inv_mul]
  linarith only [d]

#print axioms effect_cap
#print axioms group_cap

end YMCS.Five.Exterior.Slab.AlongTime.Window
