import LevelTwo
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

def shortSet (R : ℝ) : Set ℝ := Set.range fun n : ℕ => R + R/((n:ℝ)+1)

lemma short_ok (p : 0 < R) : Determines (shortSet R) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    positivity
  left
  refine ⟨R,p,?_⟩
  have u : Tendsto (fun n : ℕ => R + R/((n:ℝ)+1)) atTop (𝓝 R) := by
    simpa using (tendsto_const_nhds (x := R) |>.div_atTop
      (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right
        (show (0:ℝ) ≤ 1 by norm_num) (a := (n:ℝ))) tendsto_natCast_atTop_atTop)).const_add R
  exact mem_closure_of_tendsto u (Eventually.of_forall fun n =>
    ⟨⟨n,rfl⟩,show R + R/((n:ℝ)+1) ≠ R from (lt_add_of_pos_right _ (by positivity)).ne'⟩)

lemma short_size (p : 0 < R) (v : t ∈ shortSet R) :
    R < t ∧ t ≤ 2*R := by
  obtain ⟨n,rfl⟩ := v
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  have b : R / ((n:ℝ)+1) ≤ R :=
    div_le_self p.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  linarith

end
end YMCS.Torus.ObservationGrid
