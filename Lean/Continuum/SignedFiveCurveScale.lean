import SignedFiveCloverJet
import CloverReduced
/-! The physical center moves with the normalized complex measure. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

def microScale (b : ℝ) : ℂ := ((1:ℂ)/64) * (b:ℂ)^4

lemma beta_Y (b : ℝ) (U : Field N) (x : Site N) (p : Label) :
    Y b U x p = (b:ℂ) * baseY x p U := by
  simp only [baseY,Y,Complex.ofReal_one]
  ring

lemma expect_factor (b : ℝ) (k : ℤ) (F : Field N → ℂ) (z : ℂ) :
    Torus.expectation b k (fun U => z * F U) = z * Torus.expectation b k F := by
  simp only [Torus.expectation,mul_left_comm (density b k _) z]
  rw [integral_const_mul,mul_div_assoc]

lemma pull_target (b : ℝ) (k : ℤ) (p : Label) (x : Site N) :
    target b k p x = (b:ℂ) * baseMean b k x p := by
  simp only [target,beta_Y]
  exact expect_factor b k _ _

lemma micro_eq (q : Mesh 1) :
    microScale (beta 1 q.a) = (beta 1 q.a:ℂ) / (q.a:ℂ)^3 := by
  have v : (q.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.pos.ne'
  simp only [microScale,beta,mul_one,Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp
  ring

lemma pull_local (q : Mesh 1) (k : ℤ) (p : Label) (x : Site N) (U : Field N) :
    localQ q.a (beta 1 q.a) k p x U = microScale (beta 1 q.a) *
      (baseY x p U - baseMean (beta 1 q.a) k x p) := by
  rw [localQ,pull_target,beta_Y,micro_eq]
  ring

end YMCS.Marked.Shell.LocalPhase
end
