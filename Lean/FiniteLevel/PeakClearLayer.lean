import PeakWorkPeak
/-!
# An annulus with a surface bound by finite averaging
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}

lemma cheap_step (f : ℕ → ℝ) (hn : 0 < n) (p : 0 ≤ f 0) (e : f n ≤ n*K) :
    ∃ k < n, f (k+1) - f k ≤ K := by
  by_contra! bad
  have z := sum_lt_sum_of_nonempty (show (range n).Nonempty from ⟨0,mem_range.mpr hn⟩)
    (fun k hk => bad k (mem_range.mp hk))
  rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul] at z
  linarith only [p,e,z]

def shell (o : Site M) (h R : ℝ) :=
  zone (radius h o) (R+8) \ zone (radius h o) R

lemma shell_mem (o x : Site M) (h R : ℝ) :
    x ∈ shell o h R ↔ R < radius h o x ∧ radius h o x ≤ R+8 := by
  simp only [shell,mem_sdiff,zone,mem_filter,mem_univ,true_and,not_le,and_comm]

def volumeAt (o : Site M) (h R : ℝ) := h^3*(zone (radius h o) R).card

theorem shell_card (o : Site M) (h R : ℝ) :
    h^3*(shell o h R).card = volumeAt o h (R+8) - volumeAt o h R := by
  have z : zone (radius h o) R ⊆ zone (radius h o) (R+8) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ x, le_trans (mem_filter.mp hx).2 (by linarith)⟩
  rw [shell,card_sdiff_of_subset z,Nat.cast_sub (card_le_card z),mul_sub]
  rfl

#print axioms cheap_step
#print axioms shell_card

end YMCS.Peak.Lattice
