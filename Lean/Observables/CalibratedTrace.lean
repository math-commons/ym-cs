import CalibratedZero

/-!
# One calibrated trace at each scale suffices, at any finite upper threshold
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

lemma run_upper (p : 0 < g) (a : Candidate g k P) (u : 0 < R)
    (b : ∀ᶠ n in atTop, run P R n ≤ B) : StableRank P := by
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  refine (calibrated_iff p a u V).mp (Summable.of_norm_bounded_eventually (inv_ratio_sum B) ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b] with i h
  have m := long u i
  have v := log_mass_nn (V.heat _ _ m m) (period_pos u i)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg m.le (top_nonnegative a V m)),
    le_div_iff₀ (ratio_pos i),mul_comm _ (ratio i),← mul_assoc]
  exact v.trans h

theorem run_converges (p : 0 < g) (a : Candidate g k P) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d)) (u : 0 < R) :
    Tendsto (run P R) atTop (𝓝 (log d)) := by
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  have e := rank_price p a q v
  subst z
  exact (long_converge V q v u).congr fun n => by
    simp [run,periodAt,extra,LimitRank.excess]

def TraceCap (g : ℝ) (k : ℤ) (S R B : ℝ) :=
  ∀ᶠ n in atTop, ∃ᶠ q in base S (length R n),
    ObservationGrid.excess g k (⟨q.a,q.pos⟩,(tube n q).sides) ≤ B

lemma trace_limit (t : TrueLimit g k P) (S : ℝ) (u : 0 < R) (n : ℕ) :
    Tendsto (fun q : Mesh S => ObservationGrid.excess g k (⟨q.a,q.pos⟩,(tube n q).sides))
      (base S (length R n)) (𝓝 (run P R n)) := by
  let f : Mesh S → ObservationGrid.Input := fun q => (⟨q.a,q.pos⟩,(tube n q).sides)
  have y := tendsto_comap_iff.mp (tube_limit S (length R n) n)
  have h : Tendsto f (base S (length R n)) (approach barePeriods
      (cell (periodAt R n) (length R n) (length R n))) :=
    tendsto_comap_iff.mpr y
  exact (t _ (cell_live (period_pos u n) (long u n) (long u n))).comp h

theorem trace_cap_iff (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P)
    (s : 0 < S) (u : 0 < R) : (∃ B, TraceCap g k S R B) ↔ StableRank P := by
  constructor
  · rintro ⟨B,h⟩
    exact run_upper p a u (B:=B) (h.mono fun n e =>
      le_of_tendsto_of_frequently (trace_limit t S u n) e)
  rintro ⟨_,d,q,v⟩
  refine ⟨log d + 1,?_⟩
  filter_upwards [(run_converges p a q v u).eventually (gt_mem_nhds (lt_add_one _))] with n e
  haveI := base_live s (long u n)
  exact (((trace_limit t S u n).eventually (gt_mem_nhds e)).mono
    fun _ y => le_of_lt y).frequently

#print axioms run_upper
#print axioms run_converges
#print axioms trace_limit
#print axioms trace_cap_iff

end YMCS.Five.Exterior.Slab.AlongTime
