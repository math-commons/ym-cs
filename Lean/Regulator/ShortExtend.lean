import ShortLength
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

variable {A Y : ι → ℝ} {l r : ℕ}

lemma Band.nonzero [G.NeBot] (h : Band l r 1 G z A Y) (a : 8*r < l)
    (s : Settles G (fun i => exp (Y i))) : Settles G Y := by
  obtain ⟨v,known,_,last⟩ := h
  simp only [mul_one] at known last
  have x := known (l-3*r) (by omega) (by omega)
  have y := known (l-6*r) (by omega) (by omega)
  have w : ∀ᶠ i in G, exp (z i (l-3*r)) ^ 2 ≤ exp (z i (l-6*r)) * exp (Y i) := by
    filter_upwards [v,last] with i b e
    have d := (b 0).middle (b := l-3*r)
      (show 0 < l-6*r by omega) (show 0 < l by omega) (by omega)
    simpa only [mul_zero,sub_zero,e] using d
  have m := lower w y.exponential (by simpa only [log_exp] using x)
    (Eventually.of_forall fun _ => exp_pos _) s
  simpa only [log_exp] using m

/-- Extrapolate to l time units from all compatible times up through l-r.
The number of eigenvalues need not be bounded as the cutoff changes. -/
theorem extend [G.NeBot] {Z : ℕ → ι → ℕ → ℝ}
    (b : 0 < r) (a : 8*r < l) (h : ∀ j, Band l r (l^j) G (Z j) A Y) :
    Settles G Y := by
  have y := h 0
  rw [pow_zero] at y
  have t := y.anchor (by exact Nat.zero_lt_one) a
  have e : Tendsto (fun j : ℕ => r*l^j) atTop atTop := by
    have g := tendsto_pow_atTop_atTop_of_one_lt (show 1 < l by omega)
    exact tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ b) g
  obtain ⟨W,s⟩ := recover e
    (fun j => (h j).near (Nat.pow_pos (by omega)) a t)
  obtain ⟨X,q⟩ := (t.scale l).exponential
  apply y.nonzero a
  exact ⟨W*X,(s.mul q).congr (fun i => by simp only [← exp_add,sub_add_cancel])⟩

end
end YMCS.Torus.ShortTrace
