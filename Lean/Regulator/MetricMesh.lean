import ScaledDenominator
import MetricDisk

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

namespace Datum
variable (x : Datum) (τ : ℝ)
variable {a : Mode x.grid}
open YMCS.FourierMinimum
variable {C : Cov x.grid}

lemma separated (ht : 0 ≤ τ) :
    ∃ b : ℝ, 0 < b ∧ ∀ y : Datum, ∀ z : ℂ, ‖z‖ ≤ b → y.den τ z ≠ 0 := by
  obtain ⟨δ,p,g⟩ := den_zero τ ht
  obtain ⟨b,h,u⟩ := (den_uniform τ ht).lower p g
  exact ⟨b,h,fun y z e => norm_pos_iff.mp ((half_pos p).trans_le (u y z e))⟩

theorem metric_mesh (hc : Positive C) (f : x.Realizes τ C) (g : Along a x.dir z)
    (p : x.q+a ≠ 0) (d : x.den τ z ≠ 0) (i j : Axis) :
    x.metric τ z i j = (FourierMinimum.face (h C (x.q+a)) (Schur.k (x.q+a)) i j : ℂ) := by
  have m := x.mass_ne g p
  have u := x.den_mesh τ hc f g p
  have b := left_ne_zero_of_mul (u ▸ mul_ne_zero (pow_ne_zero 2 m) d :
    x.lead z * (size (h C (x.q+a)) (Schur.k (x.q+a)) : ℂ) ≠ 0)
  have e : x.num τ z i * x.num τ z j * x.den τ z =
      x.lead z * (size (h C (x.q+a)) (Schur.k (x.q+a)) : ℂ) *
      (C (x.q+a) i:ℂ) * (C (x.q+a) j:ℂ) := by
    rw [← u,x.cov_mesh τ f g p,x.cov_mesh τ f g p]
    ring
  rw [metric,e,FourierMinimum.face,h,h,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_inv]
  have hi : (C (x.q+a) i:ℂ) ≠ 0 := by exact_mod_cast (hc _ i).ne'
  have hj : (C (x.q+a) j:ℂ) ≠ 0 := by exact_mod_cast (hc _ j).ne'
  have hs : (size (h C (x.q+a)) (Schur.k (x.q+a)) : ℂ) ≠ 0 :=
    by exact_mod_cast (denom hc p).ne'
  field_simp

end Datum
end
end YMCS.Torus.Schur.Window
