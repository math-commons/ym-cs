import TwinRotate
/-!
# Independent central link noise is a probability law for every coupling
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

def densityN (β : ℝ) (Z : Field M) := std β Z / Probe.weight M β

lemma density_cont (β : ℝ) : Continuous (densityN (M:=M) β) :=
  (cont_std β).div_const _

lemma density_pos (β : ℝ) (Z : Field M) : 0 < densityN β Z :=
  div_pos (prod_pos fun _ _ => exp_pos _) (Probe.weight_pos _ _)

def noise (M : Shape) (β : ℝ) := (prior M).withDensity fun Z => ENNReal.ofReal (densityN β Z)

lemma frame_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Field M → E) (β : ℝ) :
    (∫ Z, f Z ∂noise M β) = ∫ Z, densityN β Z • f Z ∂prior M := by
  rw [noise,integral_withDensity_eq_integral_toReal_smul
    (density_cont _).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _ _).le]

instance prob (M : Shape) (β : ℝ) : IsProbabilityMeasure (noise M β) := by
  have e : (noise M β).real Set.univ = 1 := by
    have a := frame_integral (fun _ : Field M => (1:ℝ)) β
    simp only [integral_const,smul_eq_mul,mul_one] at a
    rw [a]
    unfold densityN
    rw [integral_div]
    have v : (∫ V : Field M, std β V ∂prior M) = Probe.weight M β :=
      integral_fintype_prod_eq_pow _
    rw [v,div_self (Probe.weight_pos _ _).ne']
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp e⟩

lemma conjugate (K Z : Field M) (β : ℝ) : densityN β (K*Z*K⁻¹) = densityN β Z := by
  simp only [densityN,std,Slice.factor,Pi.mul_apply,Pi.inv_apply,Probe.same_defect]

#print axioms prob

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
