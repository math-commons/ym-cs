import JointSquareLimit

/-!
# Equivalence of the three spatial squares criterion to thermal rank d
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

theorem square_guard_iff (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (r : 2 ≤ d) :
    (∃ R b₀, SquareBare g k d S R b₀) ↔
      ∃ R z, 0 < R ∧ Uniform (box P R) z (log d) := by
  constructor
  · rintro ⟨R,b,u⟩
    obtain ⟨L,x,v⟩ := (u.chain p a s).chain (raw_trace p a)
    have q := v.stable p a 0
    rwa [show slide P 0 = P by funext x; simp [slide]] at q
  rintro ⟨R,z,h,v⟩
  have q := error_tends h v
  have w := square_guard_tends h v
  let f := fun t => |squareGuard (Stress.rect P) d t|+1/t
  have b : Tendsto f atTop (𝓝 0) := by
    simpa [f] using w.abs.add (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop tendsto_id)
  obtain ⟨L,c⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    ((q.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))).and
      (b.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/512)))))
  obtain ⟨i,j,_⟩ := c L le_rfl
  have m (n) : L ≤ side L n :=
    le_mul_of_one_le_left i.le (one_le_pow₀ (by norm_num))
  refine ⟨L,f ∘ side L,i,r,?_,fun n => ?_,fun n => (c _ (m n)).2.2.le,b.comp (side_top i),?_⟩
  · have u := mul_pos two_pos i
    haveI : (atShape S L (2*L) (2*L)).NeBot := thermal_samples s _ (cell_live i u u)
    have y := lt_of_le_of_lt ((le_abs_self _).trans (error_ge i d (Stress.rect P))) j
    exact ((limit_cost p a s i u u d).eventually (gt_mem_nhds y)).frequently.mono fun _ t => t.le
  · dsimp only [Function.comp_apply,f]
    have t := side_pos i n
    positivity
  intro n
  have t := side_pos i n
  haveI : (atShape S (side L n) (side L n) (side L n)).NeBot := thermal_samples s _ (cell_live t t t)
  have y : -f (side L n) < squareGuard (Stress.rect P) d (side L n) := by
    unfold f
    linarith only [neg_le_abs (squareGuard (Stress.rect P) d (side L n)),one_div_pos.mpr t]
  exact ((square_sample_limit p a s t d).eventually (lt_mem_nhds y)).frequently.mono fun _ u => u.le

#print axioms square_guard_iff

end YMCS.Five.Exterior.Slab.Band
