import RegulatedAll

/-!
# The canonical surface bound fixes the bulk coefficient of the large-box test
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

lemma calibrated_bulk (a : Candidate g k P) :
    Tendsto (fun t => dens (Stress.rect P) t t t) atTop (𝓝 0) := by
  refine a.1.cubes.congr fun t => ?_
  have e : ObservationGrid.cell t t t = refPeriod t := by funext i; fin_cases i <;> rfl
  rw [LimitRank.dens,Stress.rect,e,show t^3 = t*t*t by ring]

lemma EnergySeries.calibrated (s : EnergySeries V z R) (a : Candidate g k P) (u : 0 < R) :
    z = 0 :=
  tendsto_nhds_unique (s.bulk u) (calibrated_bulk a)

lemma rank_price (p : 0 < g) (a : Candidate g k P) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d)) : z = 0 := by
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  exact (UniformGround V q v one_pos).calibrated a one_pos

lemma top_nonnegative (a : Candidate g k P) (V : Spectrum (Stress.rect P)) (i : 0 < L) :
    0 ≤ log (V.L L L 0) := by
  have w : 0 ≤ topDensity V L := by
    refine ge_of_tendsto (time_limit V i) ?_
    filter_upwards [eventually_ge_atTop L] with t y
    obtain ⟨_,_,h⟩ := a.1 L i
    have b : 0 ≤ Stress.rect P t L L :=
      (h _ (show ∀ j, L ≤ ObservationGrid.cell t L L j by
        intro j;fin_cases j;exact le_rfl;exact le_rfl;exact y)).1
    exact div_nonneg b (mul_pos (mul_pos (i.trans_le y) i) i).le
  rw [topDensity,le_div_iff₀ (mul_pos i i),zero_mul] at w
  exact w

theorem calibrated_iff (p : 0 < g) (a : Candidate g k P) (u : 0 < R)
    (V : Spectrum (Stress.rect P)) :
    Summable (fun n => length R n * log (V.L (length R n) (length R n) 0)) ↔ StableRank P := by
  rw [← energy_iff V p a u]
  have w : EnergySeries V 0 R =
      Summable (fun n => length R n * log (V.L (length R n) (length R n) 0)) := by
    simp [EnergySeries,ground]
  rw [← w]
  refine ⟨fun b => ⟨0,b⟩,?_⟩
  rintro ⟨z,s⟩
  rw [s.calibrated a u] at s
  exact s

#print axioms calibrated_bulk
#print axioms EnergySeries.calibrated
#print axioms rank_price
#print axioms top_nonnegative
#print axioms calibrated_iff

end YMCS.Five.Exterior.Slab.AlongTime
