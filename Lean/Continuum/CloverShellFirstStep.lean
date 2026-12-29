import CloverShellReferenceGrid
/-! Compare the signed diagonal with its single-vertex Wilson conditional observable, separately for both tori. -/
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

def gapCost (o : Mesh 1) (k : ℤ) (C : ℝ) :=
  Real.sqrt ((ratio o.sides (beta 1 o.a) k ^ 2 - 1) * (359 * momentBound 1 0 C 2) /
    Fintype.card (Site o.sides))

def diagSoft (k : ℤ) (o : Mesh 1) :=
  let b := beta 1 o.a
  (expectation b k (relax {(0 : Site o.sides)} b (fun U => Y b U 0 (diag 0)))).re

def diagRaw (k : ℤ) (o : Mesh 1) :=
  (target (beta 1 o.a) k (diag 0) (0 : Site o.sides)).re

lemma one_step (k : ℤ) (t : pureCap o C) :
    |diagRaw k o - diagSoft k o| ≤ gapCost o k C := by
  have h := single_saving (beta_pos o) k t.1 t.2 (0 : Site o.sides) 0 (diag 0)
  have b := (le_div_iff₀' (show (0:ℝ) < Fintype.card (Site o.sides) by positivity)).mpr h
  have z := (Real.sqrt_le_sqrt b)
  rw [Real.sqrt_sq (norm_nonneg _)] at z
  exact (Complex.abs_re_le_norm _).trans z

def firstSoft (k : ℤ) (o : Mesh 1) := (diagSoft k o - diagSoft k (refGrid o)) / o.a^3

theorem first_step (k : ℤ) (l : L ∈ sizes) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      |firstReal k o - firstSoft k o| * o.a^3 ≤ gapCost o k A + gapCost (refGrid o) k D := by
  obtain ⟨A,D,u,v,t⟩ := both_faces l
  refine ⟨A,D,u,v,?_⟩
  filter_upwards [t] with r b
  have y := pow_pos r.pos 3
  change |(diagRaw k r - diagRaw k (refGrid r)) / r.a^3 - _| * _ ≤ _
  rw [firstSoft,← sub_div,abs_div,abs_of_pos y,div_mul_cancel₀ _ y.ne',sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (one_step k b.1) (one_step k b.2))

end YMCS.Marked.Shell
end
