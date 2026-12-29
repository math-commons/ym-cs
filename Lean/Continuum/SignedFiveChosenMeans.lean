import SignedFiveReliableLaws
/-! Normalize both the physical and reference lattices within their respective accepted laws. -/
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


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

variable {R P : Selection}

def chosenTarget (k : ℤ) (R : Selection) (q : Mesh 1) (p : Label) (x : Site q.sides) :=
  filteredLaw (beta 1 q.a) k (R q) (fun U => Y (beta 1 q.a) U x p)

def chosenFirst (k : ℤ) (R P : Selection) (q : Mesh 1) : ℝ :=
  ((chosenTarget k R q (diag 0) 0).re - (chosenTarget k P (refGrid q) (diag 0) 0).re)/q.a^3

def chosenWord (k : ℤ) (R : Selection) (p : Fin n → Label) (o : Observation 1 n) :=
  changedIntrinsic (beta 1 o.grid.a) (filteredLaw (beta 1 o.grid.a) k (R o.grid)) o.node p /
    (o.grid.a:ℂ)^(3*n)

lemma Reliable.point (p : Reliable k R) (h : L ∈ sizes) (j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ (a : Label) (x : Site q.sides),
      ‖chosenTarget k R q a x - target (beta 1 q.a) k a x‖ ≤ q.a^(j+1)*beta 1 q.a := by
  obtain ⟨C,_,r⟩ := p.ready h (show 0 < 1 by decide)
  filter_upwards [r j,wide_eventually h] with q g w a x
  exact (g (fun _ => x)).entry w (beta_pos q) (filtered_div _ _ _) (fun _ => a) 0

theorem Reliable.first (p : Reliable k R) (s : Reliable k P) (h : L ∈ sizes) (j : ℕ) :
    ∀ᶠ q in approach thermalNode L,
      |chosenFirst k R P q - firstReal k q| ≤ q.a^(j+1) := by
  have d := s.point (L:=fun _ => 1) (fun _ => zero_lt_one) (j+1+4)
  filter_upwards [p.point h (j+1+4),(ref_grid_limit L).eventually d,spare_power L 8 j]
    with q a b e
  rw [chosenFirst,firstReal,← sub_div,abs_div,abs_of_pos (pow_pos q.pos _),sub_sub_sub_comm,
    ← Complex.sub_re,← Complex.sub_re]
  refine le_trans ?_ ((first_divide q (j+1)).le.trans e)
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add ((Complex.abs_re_le_norm _).trans (a _ 0))
      ((Complex.abs_re_le_norm _).trans (b _ 0)))) (pow_pos q.pos _).le

end YMCS.Marked.Shell.LocalPhase
end
