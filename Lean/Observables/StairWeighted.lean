import StairAspect

/-!
# Polynomial constants for all three single-scale scalar tests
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

variable {M i j₀ : ℕ} {e h D α₀ β ρ : ℝ}

theorem Shorter.single_iff (b : Shorter r K τ M) (q : 0 < r) (p : 0 < g)
    (a : Candidate g k P) (s : 0 < S) (h : K ≤ ratio j)
    (e : multiplierAt K (ratio j) * log r < cap r) :
    (∃ L, 0 < L ∧ OneBound g k S L r K j) ↔ Stable (Stress.rect P) r := by
  constructor
  · rintro ⟨L,u,w⟩
    have c := le_of_tendsto_of_frequently (weighted_limit p a s u K j) w
    have r := controls (unpriced p a u) (by linarith only [b.wide] : 1 ≤ K)
      (by linarith only [b.wide,h] : 3 ≤ ratio j)
    exact b.stable q p a u h (r.1.trans c) (r.2.trans c)
  rintro ⟨z,d,i,u,w⟩
  have y := mul_le_mul_of_nonneg_left
    (log_le_log (show (0:ℝ) < d by exact_mod_cast i) (Nat.cast_le.mpr u)) (multiple_pos b.wide h).le
  have t := total_limit K (by linarith only [h,b.wide] : 3 ≤ ratio j) w
  obtain ⟨L,v,m⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (y.trans_lt e)))).exists
  haveI := base_live s v
  exact ⟨L,v,(((weighted_limit p a s v K j).eventually (gt_mem_nhds m)).mono
    fun _ f => le_of_lt f).frequently⟩

def Accuracy (r : ℕ) (τ : ℝ) :=
  0 < τ ∧ cap r + τ ≤ log ((r:ℝ)+1/4) ∧ 128*τ*((r:ℝ)+1) ≤ 1 ∧ ready r 1 (3440*τ)

theorem tolerance (r : ℕ) : ∃ τ, Accuracy r τ := by
  obtain ⟨τ,_,s⟩ := budgets r
  obtain ⟨_,b⟩ := s.exists
  exact ⟨τ,b.positive,b.slack,b.count,b.exterior⟩

theorem polynomial_tests (q : 0 < r) (f : Accuracy r τ) (c : priceBound r τ ≤ K)
    (l : ℕ) :
    ((∃ L, 0 < L ∧ Reach 1 l r K L) ↔ ThermalBound.Scalar l r) ∧
    ((∃ L, 0 < L ∧ Near l r K L) ↔ ThermalBound.Scalar l r) ∧
    ∀ S : ℝ, 0 < S → ∀ j, aspect r K ≤ ratio j →
      ((∃ L, 0 < L ∧ OneBound 1 l S L r K j) ↔ ThermalBound.Scalar l r) := by
  obtain ⟨_,b⟩ := polynomial q f.1 f.2.1 f.2.2.1 f.2.2.2 c
  obtain ⟨P,a,t,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have i := standard_iff (r:=r) a
  refine ⟨(b.trial_iff q one_pos a t).trans i,(b.bare_iff q a).trans i,?_⟩
  intro S s j y
  obtain ⟨v,e⟩ := aspect_enough q b.wide y
  exact (b.single_iff q one_pos a s v e).trans i

#print axioms Shorter.single_iff
#print axioms tolerance
#print axioms polynomial_tests

end YMCS.Five.Exterior.Slab.AlongTime.Window
