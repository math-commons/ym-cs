import TorusMarkSine
/-! Average the four transported faces without changing their base point. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


open Matrix
abbrev Corners := Bool × Bool

def blades (U : Field N) (x : Site N) (i : Axis) (t : Corners) :=
  leaf U x (i+1) (i+2) t.1 t.2

def plaquettes (A : Corners → SU) := (∑ t, loss (A t)) / 4

def mismatch (A B : Corners → SU) :=
  (∑ s, ∑ t, loss ((A s)⁻¹ * B t)) / 16

def residual (A B : Corners → SU) :=
  plaquettes A * plaquettes B + mismatch A B

def component (A B : Corners → SU) :=
  plaquettes A + plaquettes B - residual A B

theorem joined (A B : Corners → SU) :
    (∑ s, ∑ t, (halfTrace (A s) * halfTrace (B t) - halfTrace ((A s)⁻¹*B t))) =
      -16 * component A B := by
  have h (X : Corners → SU) : ∑ t, halfTrace (X t) = 4-4*plaquettes X := by
    simp only [plaquettes,loss,sum_sub_distrib,sum_const,card_univ,Corners,
      Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    ring
  have u : ∑ s, ∑ t, halfTrace ((A s)⁻¹*B t) = 16-16*mismatch A B := by
    simp only [mismatch,loss,sum_sub_distrib,sum_const,card_univ,Corners,
      Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    ring
  simp only [sum_sub_distrib,← mul_sum,← sum_mul]
  rw [h,h,u,component,residual]
  ring

lemma sum_sine (U : Field N) (x : Site N) (i : Axis) :
    clover U x i = (8 * Complex.I)⁻¹ • ∑ t, leafSine (blades U x i t) := by
  rw [Fintype.sum_prod_type]
  rfl

end YMCS.Marked.Stencil
end
