import ScaledCovariance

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

def Realizes (x : Datum) (τ : ℝ) (C : Cov x.grid) :=
  ∀ p, p ≠ 0 → ∀ i, (C p i:ℂ) = formula τ x.n x.d x.a p i

lemma cov_mesh (f : x.Realizes τ C) (g : Along a x.dir z) (p : x.q+a ≠ 0) (i : Axis) :
    x.num τ z i = x.mass z * (C (x.q+a) i:ℂ) := by
  rw [scaled_num x τ g p,f _ p]

lemma pure_cancel {t e b r l w c : ℂ} (u : b = l*r+w*e)
    (v : b = w*c) (_s : w ≠ 0) (p : c ≠ 0) :
    w*t - w^2*(t*e/b) = l*(c⁻¹*(t*r)) := by
  rw [v]
  field_simp
  linear_combination t*(u-v)

theorem den_mesh (hc : Positive C) (f : x.Realizes τ C) (g : Along a x.dir z)
    (p : x.q+a ≠ 0) :
    x.mass z ^ 2 * x.den τ z =
      x.lead z * (size (h C (x.q+a)) (Schur.k (x.q+a)) : ℂ) := by
  rw [den,mul_sub,mul_one,mul_sum]
  nth_rw 1 [show x.mass z ^ 2 = ∑ i, x.mass z * x.tile z i by
    rw [← mul_sum,pow_two]; rfl]
  rw [← sum_sub_distrib,size,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Complex.ofReal_mul,← tile_mesh x g i,h,Complex.ofReal_inv]
  exact pure_cancel rfl (x.cov_mesh τ f g p i) (x.mass_ne g p)
    (by exact_mod_cast (hc _ i).ne')

end Datum
end
end YMCS.Torus.Schur.Window
