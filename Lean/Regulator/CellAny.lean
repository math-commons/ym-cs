import CellEvents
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

variable {m : ℕ}


theorem ForwardHistory.free (v : ForwardHistory l τ r ρ k n B W X Y) (s : ℝ) :
    ForwardHistory l τ s s k n B W X X := by
  induction v with
  | bare => exact .bare _ _
  | next _ _ p e _ ih => exact .next ih (Cut.whole _ _) p e (fun _ _ _ _ => rfl)

lemma above_two (p : 2 < r) : Faces W X r A := by
  intro e
  have y : (badFace r e).w = fun _ => 0 := by
    funext U
    have l := (Coupling.shift_bounds (face U e.1 (e.2+1) (e.2+2))).1
    have q : ¬ r < defect (face U e.1 (e.2+1) (e.2+2)) := by
      unfold defect
      unfold Coupling.shiftCost at l
      linarith
    simp only [badFace,Test.restrict,Set.indicator,Set.mem_setOf_eq,q,if_false]
  simp only [Test.rare,Test.pure,Test.doubled,y,mul_zero,integral_zero,zero_div]
  exact ⟨(exp_pos _).le,(exp_pos _).le⟩

def goodRate (t τ R : ℝ) := unitRate t τ * min 1 (R/2)

lemma good_pos (ht : 0 < t) (hτ : 0 < τ) (p : 0 < R) : 0 < goodRate t τ R :=
  mul_pos (unit_pos ht hτ) (by positivity)

lemma recover (p : 0 < R) (a : 0 ≤ A) (b : 1 ≤ B)
    (h : ∀ n, ∀ u : ℝ, 0 < u → u ≤ R → A+11*log B ≤ unitRate t τ*u*B →
      FaceRound l τ u u k m n (unitRate t τ*u) B)
    (v : ForwardHistory l τ r ρ k n B W X Y) (w : Tall (2*m) M)
    (s : ℝ) (q : 0 ≤ s) : Faces W X s (goodRate t τ R*s*B - A - 11*log B) := by
  by_cases z : 2 < s
  · exact above_two z
  let u := min 1 (R/2) * s
  have u₀ : 0 ≤ u := by unfold u; positivity
  have u₁ : u ≤ R := by
    unfold u
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) q).trans
      (by nlinarith)
  have u₂ : u ≤ s := mul_le_of_le_one_left q (min_le_left _ _)
  rw [show goodRate t τ R*s = unitRate t τ*u by unfold goodRate u; ring]
  rcases le_or_gt (unitRate t τ*u*B) (A+11*log B) with g|g
  · exact trivial_faces (v.free s) (by linarith)
  have d : 0 < u := u₀.lt_of_ne (by
    intro e
    rw [← e,mul_zero,zero_mul] at g
    linarith [log_nonneg b])
  have t₁ := v.free u
  have good := (t₁.process.pairs t₁.original.1).1
  have y := (h n u d u₁ g.le t₁ (fun i => le_trans (by omega) (w i))).2 w
  exact faces_mono good t₁.original.2.1 y u₂ (by linarith [log_nonneg b])

end
end YMCS.Torus.Vacuum.Forest
