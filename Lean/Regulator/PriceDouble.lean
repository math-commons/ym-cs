import PriceStrip
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

def regular (q : Bool → ℝ) : Prop := Settles ⊤ q

lemma equal_regular {q : Bool → ℝ} (h : q true = q false) : regular q := by
  refine ⟨q false,tendsto_const_nhds.congr (fun b => ?_)⟩
  cases b
  · rfl
  exact h.symm

lemma regular_equal {q : Bool → ℝ} (h : regular q) : q true = q false := by
  obtain ⟨z,g⟩ := h
  have e (b : Bool) : q b = z := by
    have w : Tendsto (fun _ : ℕ => q b) atTop (𝓝 z) := g.comp (f := fun _ : ℕ => b)
      (show Tendsto (fun _ : ℕ => b) atTop ⊤ from le_top)
    exact tendsto_nhds_unique tendsto_const_nhds w
  exact (e true).trans (e false).symm

lemma step_time {u : ℕ} {v : Bool → Period → ℝ}
    (t₀ : 0 < t) (x₀ : 0 < x) (y₀ : 0 < y) (w : ∀ b, Spectrum (v b))
    (z : ∀ r : ℝ, 0 < r → r ≤ 8*t/9 → regular (fun b => v b (cell r x y)))
    (b : 0 < u) :
    Band 9 1 u ⊤ (fun a n => v a (cell (n*(t/(9*u))) x y))
      (fun a => v a (cell (t/9) x y)) (fun a => v a (cell t x y)) := by
  refine ⟨Eventually.of_forall (fun i => w i _ _ _ (by positivity) x₀ y₀),?_ ,
    Eventually.of_forall (fun i => ?_),Eventually.of_forall (fun i => ?_)⟩
  · intro j q p
    apply z _ (by positivity)
    have h : (j:ℝ) ≤ 8*u := by exact_mod_cast p
    field_simp
    linarith only [h]
  · dsimp only
    rw [show (u:ℝ)*(t/(9*(u:ℝ)))=t/9 by field_simp]
  · dsimp only
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]

end
end YMCS.Torus.ObservationGrid
