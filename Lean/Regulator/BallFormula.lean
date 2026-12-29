import BallTaylor
import StencilUniform
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

variable {η : ℝ} {j : Bool} {U : Field M}
open YMCS.Torus.Squares (LiftChain coercivity)

def rowCost (k : ℤ) (r K ρ C : ℝ) := C + |detPrice k r K ρ|

/-- Representation in the output chart. R is the difference of
log corrections per site after normalization at identity. -/
def ReadsOn (F : Field M → ℝ) (j : Bool) (k : ℤ) (B η C : ℝ)
    (U : Field M) (A : ℝ) :=
  ∃ (V : Field M) (R : Site M → ℝ), Small η V ∧ energy V = energy U ∧
    (∀ x, |R x| ≤ C) ∧
    F U = F 1 * exp (-(B*A)+∑ x, R x) * detFactor j k V

theorem ReadsOn.expansion (h : ReadsOn F j k B η C U A)
    (w : WilsonFree.Window r K ρ η) :
    ∃ z, F U = F 1 * exp (-(B*A)+z) ∧ |z| ≤ rowCost k r K ρ C * count M := by
  obtain ⟨V,R,m,_,v,e⟩ := h
  obtain ⟨z,o,y⟩ := detFactor.logarithm w k m j
  have b := (abs_sum_le_sum_abs R univ).trans (sum_le_sum (s := univ) (fun x _ => v x))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at b
  refine ⟨(∑ x, R x)+z,?_,?_⟩
  · rw [e,o,mul_assoc,← exp_add,add_assoc]
  · rw [rowCost,add_mul]
    exact (abs_add_le _ _).trans (add_le_add b y)

/-- Two radii. On the support a small representative admits a
stationary history. On the smaller link product a radial Taylor
expansion suffices and no choice of stationary frame is needed. -/
structure BallData (l : ℕ+) (τ : ℝ) (F : Field M → ℝ) (j : Bool) (k : ℤ)
    (B η C D : ℝ) : Prop where
  identity : 0 < F 1
  positive : ∀ U, F U ≠ 0 →
    ∃ (V : Field M) (A ε : ℝ), flat 1 V ∧ energy V = energy U ∧
      LiftChain l τ V A ε ∧ 32*ε ≤ 1 ∧ ReadsOn F j k B η C U A
  full : ∀ U, (∀ e, defect (U e) ≤ B⁻¹) →
    ∃ A, InnerSeries M B A D ∧ ReadsOn F j k B η C U A

theorem BallData.link (a : BallData l τ F j k B η C D) (w : WilsonFree.Window r K ρ η)
    (hl : 2 ≤ l.val) (p : 0 < τ) (d : 2 ≤ H) (s : 2*τ ≤ H^2)
    (b : 0 ≤ B) (z : 0 ≤ D) (e : t ≤ coercivity H) :
    LinkBall F B (rowCost k r K ρ C + D) t where
  inside V f := by
    obtain ⟨A,y,g⟩ := a.full V f
    obtain ⟨x,m,u⟩ := g.expansion w
    rw [m]
    apply mul_le_mul_of_nonneg_left _ a.identity.le
    exact exp_le_exp.mpr (by linarith only [y.upper b,(abs_le.mp u).1])
  upper V f := by
    obtain ⟨W,A,ε,small,id,h,t₀,g⟩ := a.positive V f
    have u := h.lower hl p d s t₀ small
    rw [id] at u
    obtain ⟨x,m,j⟩ := g.expansion w
    rw [m,gauge,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ a.identity.le
    have v := (mul_le_mul_of_nonneg_right e (energy_nonneg V)).trans u
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left v b,
      (abs_le.mp j).2,mul_nonneg z (count_pos M).le])

end
end YMCS.Torus.Vacuum.Forest
