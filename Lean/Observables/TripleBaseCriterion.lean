import TripleBaseCutoff

/-!
# One inequality on two squares is equivalent to the rank bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

theorem Budget.necessary (b : Budget r K τ N) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (h : K ≤ ratio j) (e : multiplierAt K (ratio j) * log r < cap r)
    (v : Stable (Stress.rect P) r) :
    ∀ᶠ L in atTop, ∀ᶠ o in base S L, weighted g k K j o < cap r := by
  obtain ⟨z,d,q,u,w⟩ := v
  have y := mul_le_mul_of_nonneg_left
    (log_le_log (show (0:ℝ) < d by exact_mod_cast q) (Nat.cast_le.mpr u)) (multiple_pos b.wide h).le
  have t := total_limit K (by linarith only [h,b.wide] : 3 ≤ ratio j) w
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds (y.trans_lt e))] with L i m
  exact (weighted_limit p a s i K j).eventually (gt_mem_nhds m)

theorem Budget.single_iff (b : Budget r K τ N) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (q : 0 < r) (h : K ≤ ratio j) (e : multiplierAt K (ratio j) * log r < cap r) :
    (∃ L, 0 < L ∧ OneBound g k S L r K j) ↔ Stable (Stress.rect P) r := by
  refine ⟨fun ⟨_,u,w⟩ => b.sufficient p a s q u h w,fun v => ?_⟩
  obtain ⟨L,u,m⟩ := ((eventually_gt_atTop 0).and (b.necessary p a s h e v)).exists
  haveI := base_live s u
  exact ⟨L,u,(m.mono fun _ f => f.le).frequently⟩

theorem two_squares (q : 0 < r) :
    ∃ K : ℝ, 6 ≤ K ∧ ∀ᶠ j in atTop, ∀ l : ℕ, ∀ S : ℝ, 0 < S →
      ((∃ L, 0 < L ∧ OneBound 1 l S L r K j) ↔ ThermalBound.Scalar l r) := by
  obtain ⟨_,_,v⟩ := budgets r
  obtain ⟨i,b⟩ := v.exists
  refine ⟨_,b.wide,?_⟩
  filter_upwards [ratio_grows.eventually (suitable q (ratio i))] with j w l S s
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (b.single_iff one_pos a s q w.1 w.2).trans (standard_iff a)

#print axioms Budget.necessary
#print axioms Budget.single_iff
#print axioms two_squares

end YMCS.Five.Exterior.Slab.AlongTime.Window
