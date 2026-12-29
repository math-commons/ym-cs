import SheetQuiet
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

lemma Candidate.band (v : Candidate 4 k f) (hl : 2 ≤ l.val) (p : 0 < R)
    (b : 54*R^3 ≤ r.V) (h : ShortTriple R t x y)
    {J : ℕ → ℝ} (q : ∀ j, 0 < J j) (z : Tendsto J atTop atTop) (d : ℕ → ℕ) :
    ∃ (S : ℕ → ℝ) (N : ℕ → ℕ), (∀ i, Reach l (J i) (d i) (S i) (N i)) ∧
      Tendsto (fun i => r.observe R t x y (S i) (N i)) atTop (𝓝 (defect f t x y)) := by
  obtain ⟨_,a,u,c,w⟩ := v
  obtain ⟨S,N,φ,e⟩ := reach_sequence hl u c q d
  have k (i) := (e i).1.1
  exact ⟨S,N,fun i => (e i).1,w.observe p h b (fun i => (q i).trans_le (k i))
    (tendsto_atTop_mono k z) (φ := φ) (fun i => (e i).2)⟩

lemma narrow_limit {H : ℝ → ℕ → ℝ} {J : ℕ → ℝ} {d : ℕ → ℕ}
    (e : ∀ i, Narrow l H (J i) (1/((i:ℝ)+1)) (d i))
    {s t : ℝ}
    (u : ∃ (S : ℕ → ℝ) (N : ℕ → ℕ), (∀ i, Reach l (J i) (d i) (S i) (N i)) ∧
      Tendsto (fun i => H (S i) (N i)) atTop (𝓝 s))
    (v : ∃ (S : ℕ → ℝ) (N : ℕ → ℕ), (∀ i, Reach l (J i) (d i) (S i) (N i)) ∧
      Tendsto (fun i => H (S i) (N i)) atTop (𝓝 t)) : s = t := by
  obtain ⟨S,N,a,b⟩ := u
  obtain ⟨T,M,m,c⟩ := v
  have z : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i : ℕ =>
      le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) (a := (i:ℝ))) tendsto_natCast_atTop_atTop)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto' (b.sub c).abs z fun i => e i _ _ _ _ (a i) (m i)))

end
end YMCS.Torus.ObservationGrid
