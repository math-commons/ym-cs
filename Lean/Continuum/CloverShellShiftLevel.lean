import CloverShellPureSquare
/-! Separate the entire signed correction from the pure value in the diagonal difference at identical spacing. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}

def switchCost (o : Mesh 1) (k : ℤ) (C : ℝ) :=
  Real.sqrt ((ratio o.sides (beta 1 o.a) k ^ 2 - 1) * momentBound 1 0 C 2)

lemma diag_switch (k : ℤ) (t : pureCap o C) :
    |diagRaw k o - diagRaw 0 o| ≤ switchCost o k C := by
  have p := beta_pos o
  have h := (signed_change_cost p.le k (Y_continuous (beta 1 o.a) (0 : Site o.sides) (diag 0))).trans
    (mul_le_mul_of_nonneg_left (cost_Y p t.2 _ _) (variance_price p.le k _))
  have z := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _)] at z
  exact (Complex.abs_re_le_norm _).trans z

theorem first_switch (k : ℤ) (l : L ∈ sizes) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      |firstReal k o - firstReal 0 o| * o.a^3 ≤ switchCost o k A + switchCost (refGrid o) k D := by
  obtain ⟨A,D,u,v,t⟩ := both_faces l
  refine ⟨A,D,u,v,?_⟩
  filter_upwards [t] with r b
  have y := pow_pos r.pos 3
  change |(diagRaw k r - diagRaw k (refGrid r)) / r.a^3 -
    (diagRaw 0 r - diagRaw 0 (refGrid r)) / r.a^3| * _ ≤ _
  rw [← sub_div,abs_div,abs_of_pos y,div_mul_cancel₀ _ y.ne',sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (diag_switch k b.1) (diag_switch k b.2))

end YMCS.Marked.Shell
end
