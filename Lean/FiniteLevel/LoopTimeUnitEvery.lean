import LoopTimeUnitCriteria
/-!
# One-step slab tests for all subsequences and a finite certificate excluding a gap
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open Transfer CommonTime
namespace Grid
variable {G : Grid ℕ} {l : ℕ} {z : ℕ → ℤ} {μ : ℝ} {S : Data}

variable {D : RowsAt ℕ}

def UniformSlab (G : Grid ℕ) (D : RowsAt ℕ) (μ : ℝ) : Prop :=
  ∀ (v : TestWord) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop, G.excess D μ v j ≤ ε

def UniformActivity (G : Grid ℕ) (D : RowsAt ℕ) : Prop :=
  ∃ (F : Finset TestWord) (c : ℝ), 0 < c ∧
    ∀ᶠ j in atTop, ∃ v ∈ F, c ≤ G.sizeAt D v j

theorem every_slab (d : G.Grows atTop) (r : G.Consistent l D) :
    G.Every l (HasGap μ) ↔ G.UniformSlab D μ := by
  constructor
  · intro h v ε p
    by_contra! q
    obtain ⟨φ,S,e,a,k⟩ := extracted d l q
    obtain ⟨H,i,j,z,⟨A⟩⟩ := a.euclidean.reconstruct
    have n := (A.slab_gap μ).mp (h φ e S a H A) v
    exact (p.trans_le (ge_of_tendsto (Consistent.excess r e a v μ)
      (Eventually.of_forall fun n => (k n).le))).not_ge n
  intro h φ e S a H _ _ _ A
  refine (A.slab_gap μ).mpr fun v => ?_
  by_contra! p
  obtain ⟨ε,q,b⟩ := exists_between p
  obtain ⟨j,c,m⟩ := ((Consistent.excess r e a v μ).eventually_const_lt b |>.and
    (e.tendsto_atTop.eventually (h v ε q))).exists
  exact c.not_ge m

theorem every_trial (d : G.Grows atTop) (r : G.Consistent l D) :
    G.Every l Signal ↔ G.UniformActivity D := by
  constructor
  · intro h
    by_contra! q
    unfold UniformActivity at q
    push Not at q
    obtain ⟨φ,z,S,Q,k,y,g,e⟩ := choose_rows d l
      (fun n => q (tests n) (1 / ((n:ℝ)+1)) (by positivity))
    obtain ⟨H,i,j,f,⟨A⟩⟩ := g.euclidean.reconstruct
    obtain ⟨v,b⟩ := A.slab_active.mp (A.signal_iff.mpr (h φ k.1 S g))
    apply b.not_ge
    refine le_of_tendsto_of_tendsto (Consistent.size r k.1 g v)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp y.tendsto_atTop) ?_
    filter_upwards [y.tendsto_atTop.eventually (tests_exhaust v)] with n m
    exact (e n _ m).le
  rintro ⟨F,c,p,h⟩ φ e S a
  obtain ⟨v,_,b⟩ := (frequently_exists_finset F).mp
    (e.tendsto_atTop.eventually h).frequently
  obtain ⟨H,i,j,f,⟨A⟩⟩ := a.euclidean.reconstruct
  have w := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    (Consistent.size r e a v) b
  exact A.signal_iff.mp (A.slab_active.mpr ⟨v,p.trans_le w⟩)

theorem veto (r : G.Consistent l D) (F : Finset TestWord) {c : ℝ} (p : 0 < c)
    (h : ∀ᶠ j in atTop, ∃ v ∈ F, c ≤ G.excess D μ v j) :
    ¬ G.GappedLimit l μ := by
  intro a
  obtain ⟨v,d,_,q⟩ := a.slab r
  obtain ⟨j,⟨_,k⟩,x,y,b⟩ := ((q F (c/2) (by positivity)).and_eventually h).exists
  exact (half_lt_self p).not_ge (b.trans (k x y))

end Grid

#print axioms Grid.every_slab
#print axioms Grid.every_trial
#print axioms Grid.veto

end YMCS.Torus.WilsonLoop.Time
