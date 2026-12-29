import SheetRounding
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

lemma in_room (p : 0 < R) (f : 0 < F) (v : 54*R^3 ≤ V)
    (b : ∀ i, R*F ≤ ((M i).val:ℝ) ∧ ((M i).val:ℝ) ≤ (3*R)*F) :
    WindowSize R V F M ∧ WindowSize R V F (twiceTime M) := by
  have q : 2*Vacuum.Forest.count M ≤ V*F^3 := by
    rw [count_three]
    calc
      _ ≤ 2*(3*R*F*(3*R*F)*(3*R*F)) := by
        gcongr
        all_goals exact (b _).2
      _ = 54*R^3 * F^3 := by ring
      _ ≤ V*F^3 := by gcongr
  refine ⟨⟨fun i => (b i).1,by linarith [Vacuum.Forest.count_pos M]⟩,?_,by rwa [twice_count]⟩
  intro i
  fin_cases i
  · exact (b 0).1
  · exact (b 1).1
  simp [twiceTime]
  linarith [(b 2).1,mul_pos p f]

lemma ShortTriple.room (h : ShortTriple R t x y) (p : 0 < R) (q : 54*R^3 ≤ V)
    (v : R⁻¹ ≤ F) : WindowSize R V F (atStop t x y F) ∧
      WindowSize R V F (twiceTime (atStop t x y F)) :=
  in_room p ((inv_pos.mpr p).trans_le v) q (h.stop p v)

lemma Recipe.exists_radius (r : Recipe l τ k) :
    ∃ R : ℝ, 0 < R ∧ 54*R^3 ≤ r.V := by
  have d := r.charges.1
  let R := min 1 (r.V/54)
  have h : 0 < R := by unfold R; positivity
  have u : R^3 ≤ R := pow_le_of_le_one h.le (min_le_left _ _) (by decide)
  exact ⟨R,h,by linarith [show R ≤ r.V/54 from min_le_right _ _]⟩

end
end YMCS.Torus.ObservationGrid
