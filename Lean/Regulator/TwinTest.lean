import TwinRead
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

lemma Recipe.validCover_of_single (p : 0 < R) (q : 54*R^3 ≤ r.V)
    (u : SingleHistory r.setup r.γ r.D R) : r.validCover R := by
  obtain ⟨e,z,c⟩ := u
  obtain ⟨σ,j,m⟩ := r.charges.2.2.2 R p
  have b := r.charges.2.1
  refine ⟨fun F => 4*e F + sheetError r.d σ r.V F,?_,?_⟩
  · simpa only [mul_zero,zero_add] using (z.const_mul 4).add (sheet_error r.V b j)
  filter_upwards [c,m,sheet_small b,z.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop R⁻¹] with F i v d h a
  intro t x y l n
  have f := (inv_pos.mpr p).trans_le a
  let M := atStop t x y F
  obtain ⟨L,U⟩ := l.room p q a
  have A := (l.room p le_rfl a).1
  have g := v.selected_data U n
  have w := i (twoFold M) (twice_count M) A (v.2.2 M L).1 n g.1
  obtain ⟨j₁,j₂,j₃⟩ := w.difference g.1 g.2.1.1 g.cap.1 h d (twice_count M) f v.2.1 L.1
  refine ⟨⟨w.1,w.2.1,j₁,j₂⟩,j₃.trans ?_⟩
  have y := mul_le_mul_of_nonneg_right U.2 (exp_pos (-(σ*F))).le
  have z : 0 ≤ Vacuum.Forest.count (twiceTime M) * exp (-(σ*F)) :=
    mul_nonneg (Vacuum.Forest.count_pos _).le (exp_pos _).le
  unfold sheetError
  change Vacuum.Forest.count (twiceTime M) * _ ≤ _ at y
  change 4*e F + _ + Vacuum.Forest.count (twiceTime M) * _ ≤ _
  linarith only [z,y,exp_pos (-(r.d/8*F))]

end
end YMCS.Torus.ObservationGrid
