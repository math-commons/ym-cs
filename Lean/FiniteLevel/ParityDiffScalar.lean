import ParityDiffTrig
/-!
# Mesh-uniform differences of the exact Wilson scalar

Subtract the diagonal value times the clover filters. The result
costs at most one power of the transfer scale, including its scaled
forward differences of any fixed order.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}
namespace Sample
variable {f g : Sample → ℕ → ℝ} {x y : Sample → ℝ} {d : ℕ}
open YMCS.Terminal.Band

lemma initial_even (d : ℕ) :
    Match d (fun i _ => even i.initial) (fun i => even i.initial) :=
  (((Match.const 2).sub (initial_cos 0 d)).sub (initial_cos 1 d)).sub (initial_cos 2 d)

lemma final_even (d : ℕ) :
    Match d (fun i n => even (i.finalQ n)) (fun i => even i.initial) :=
  (((Match.const 2).sub (final_cos 0 d)).sub (final_cos 1 d)).sub (final_cos 2 d)

lemma initial_mass (d : ℕ) :
    Match d (fun i _ => mass i.initial) (fun i => mass i.initial) :=
  ((((initial_even d).sq.add (initial_sin 0 d).sq).add (initial_sin 1 d).sq).add
    (initial_sin 2 d).sq)

lemma final_mass (d : ℕ) :
    Match d (fun i n => mass (i.finalQ n)) (fun i => mass i.initial) :=
  ((((final_even d).sq.add (final_sin 0 d).sq).add (final_sin 1 d).sq).add
    (final_sin 2 d).sq)

def numerator (p r : Triple) :=
  -4 * oriented (even p) (sine p) (sinMean p r) (cosMean p r)

theorem numerator_match (d : ℕ) :
    Match d (fun i n => numerator i.initial (i.finalQ n)) (fun i => numerator i.initial i.initial) := by
  have x (a) := ((initial_sin a d).add (final_sin a d)).half
  have y (a) := ((initial_cos a d).add (final_cos a d)).half
  have z (a) (b c : Axis) := (((initial_sin a d).mul (x a)).mul (y b)).mul (y c)
  have t := (((initial_even d).mul (y 0)).mul (y 1)).mul (y 2)
  exact (Match.const (-4)).mul (((t.sub (z 0 1 2)).sub (z 1 0 2)).sub (z 2 0 1))

theorem scalar_match (d : ℕ) :
    Match d (fun i n => scalar i.initial (i.finalQ n)) (fun i => scalar i.initial i.initial) := by
  have h (p r : Triple) : 1 ≤ mass p * mass r := one_le_mul_of_one_le_of_one_le (gap p) (gap r)
  have b := ((initial_mass d).mul (final_mass d)).inv (fun i n => h i.initial (i.finalQ n))
    (fun i => h i.initial i.initial)
  simp only [Bloch.scalar,div_eq_mul_inv]
  exact (numerator_match d).mul b

def defect (i : Sample) (n : ℕ) :=
  scalar i.initial (i.finalQ n) - scalar i.initial i.initial * filters (i.atZ n)

theorem defect_bound (d : ℕ) :
    Control span d (fun i n => defect i n / i.scale) := by
  have t := scalar_match d
  have b : Match d (fun i _ => scalar i.initial i.initial)
      (fun i => scalar i.initial i.initial) := .fixed t.base.bound
  simpa only [mul_one,sub_self,sub_zero,defect] using (t.sub (b.mul (filter_match d))).error

theorem kernel_defect (d : ℕ) :
    Control span d (fun i n => gradient i n * defect i n) := by
  have e : (fun i n => gradient i n * defect i n) =
      (fun i n => i.scale * gradient i n * (defect i n / i.scale)) := by
    funext i n
    field_simp [i.scale_pos.ne']
  rw [e]
  exact (kernel_control d).mul (defect_bound d)

#print axioms numerator_match
#print axioms scalar_match
#print axioms defect_bound
#print axioms kernel_defect
end Sample
end YMCS.Curvature.Block.Wilson.Differences
end
