import SingleThreshold

/-!
# One spatial size and one exterior coefficient on the physical trace
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

/-- This bound uses a single spatial pair, independently of any splitting
of the first r heat weights. -/
def Sufficient (r : ℕ) (ε : ℝ) :=
  ∀ F, Trace F → seed F (r+1) ≤ degree r ^ (r+1) * ε → Stable F r

theorem positive (q : 0 < r) : ∃ ε : ℝ, 0 < ε ∧ Sufficient r ε := by
  obtain ⟨δ,e,h⟩ := threshold r 1
  have i : 0 < degree r ^ (r+1) := by unfold degree; positivity
  refine ⟨_,div_pos e i,fun F a b => eventual_rank a q one_pos (h F a ?_)⟩
  rwa [mul_div_cancel₀ _ i.ne'] at b

lemma seed_physical (P : Period → ℝ) (R : ℝ) (r : ℕ) :
    seed (box P (4*R)) (r+1) = degree r ^ (r+1) * probExterior (box P R) r (2,2) := by
  unfold seed score probExterior probMoment logPower
  simp only [degree,Nat.cast_add,Nat.cast_one,box,
    show 1/4*(4*R) = R by ring,show 1/2*(4*R) = 2*R by ring,one_mul,
    show ∀ i : ℕ, i*(1/4:ℝ)*(4*R) = i*R from fun _ => by ring]

theorem Sufficient.rank (h : Sufficient r ε) (a : Candidate g₂ k P) (q : 0 < g₂) (u : 0 < R)
    (d : probExterior (box P R) r (2,2) ≤ ε) : Stable (Stress.rect P) r := by
  have g : 0 < 4*R := by positivity
  have m := unpriced q a g
  obtain ⟨w,b,i,j,v⟩ := h _ m (by
    rw [seed_physical]
    exact mul_le_mul_of_nonneg_left d (by unfold degree; positivity))
  obtain ⟨μ,t,f⟩ := v.fast i m
  exact ⟨_,b,i,j,InfiniteBox.Cylinder.uniform_log
    (ThermalBound.resize g f) i (div_pos t g)⟩

theorem square_limit_zero (v : Stable (Stress.rect P) r) :
    Tendsto (fun R => probExterior (box P R) r (2,2)) atTop (𝓝 0) := by
  obtain ⟨u,d,p,q,h⟩ := v
  rw [show Stress.rect P = box P 1 by funext t x y; simp [box,Stress.rect]] at h
  have e : (2:ℝ) ∈ Set.Icc 1 (width r) := by
    constructor
    · norm_num
    unfold width degree
    linarith
  exact large_exterior h one_pos p q ⟨e,e⟩

theorem Sufficient.iff_rank (h : Sufficient r ε) (j : 0 < ε) (a : Candidate g₂ k P)
    (q : 0 < g₂) :
    (∃ R, 0 < R ∧ probExterior (box P R) r (2,2) ≤ ε) ↔ Stable (Stress.rect P) r := by
  refine ⟨fun ⟨_,p,b⟩ => h.rank a q p b,fun v => ?_⟩
  exact ((eventually_gt_atTop 0).and
    (((square_limit_zero v).eventually (gt_mem_nhds j)).mono fun _ k => le_of_lt k)).exists

#print axioms positive
#print axioms seed_physical
#print axioms Sufficient.rank
#print axioms square_limit_zero
#print axioms Sufficient.iff_rank

end YMCS.Five.Exterior.OneSquare
