import LoopTimeSquareSlab
/-!
# Finite consistency tests for activity and spectral inequalities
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

structure Diagnostic (G : Grid ℕ) (l : ℕ) (μ : ℝ) where
  value : TestWord → ℕ → ℝ
  limit : Data → TestWord → ℝ
  converges : ∀ {φ : ℕ → ℕ} {S : Data}, StrictMono φ → (G.along φ).HasLimit atTop l S →
    ∀ v, Tendsto (value v ∘ φ) atTop (𝓝 (limit S v))
  exact_gap : ∀ {S : Data} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Model S E), Gap (reduced A.flow) μ ↔ ∀ v, limit S v ≤ 0

def Viable (G : Grid ℕ) (D : RowsAt ℕ) (value : TestWord → ℕ → ℝ) : Prop :=
  ∃ (a : TestWord) (c : ℝ), 0 < c ∧ ∀ (F : Finset TestWord) (ε : ℝ), 0 < ε →
    ∃ᶠ j in atTop, c ≤ G.sizeAt D a j ∧ ∀ v ∈ F, value v j ≤ ε

def EventualBound (value : TestWord → ℕ → ℝ) : Prop :=
  ∀ (v : TestWord) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop, value v j ≤ ε

variable (B : G.Diagnostic l μ)

theorem Diagnostic.selected (d : G.Grows atTop) (r : G.Consistent l D) :
    G.Viable D B.value ↔ G.GappedLimit l μ := by
  constructor
  · rintro ⟨a,c,p,u⟩
    obtain ⟨φ,z,S,Q,k,y,g,e⟩ := choose_rows d l
      (fun n => u (tests n) (1 / ((n:ℝ)+1)) (by positivity))
    obtain ⟨H,i,j,f,⟨A⟩⟩ := g.euclidean.reconstruct
    refine ⟨φ,Q,S,H,i,j,f,A,k,g,A.slab_active.mpr ⟨a,p.trans_le ?_⟩,(B.exact_gap A).mpr ?_⟩
    · exact ge_of_tendsto (Consistent.size r k.1 g a) (Eventually.of_forall fun n => (e n).1)
    intro v
    refine le_of_tendsto_of_tendsto (B.converges k.1 g v)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp y.tendsto_atTop) ?_
    filter_upwards [y.tendsto_atTop.eventually (tests_exhaust v)] with n q
    exact (e n).2 _ q
  rintro ⟨φ,_,S,H,i,j,f,A,k,g,u,p⟩
  obtain ⟨v,a⟩ := A.slab_active.mp u
  obtain ⟨c,m,b⟩ := exists_between a
  refine ⟨v,c,m,fun F ε q => k.1.tendsto_atTop.frequently (Eventually.frequently ?_)⟩
  refine (((Consistent.size r k.1 g v).eventually_const_lt b).mono
    fun _ h => h.le).and ?_
  exact (eventually_all_finset F).mpr fun w _ =>
    ((B.converges k.1 g w).eventually_lt_const
      (((B.exact_gap A).mp p w).trans_lt q)).mono fun _ h => h.le

theorem Diagnostic.every (d : G.Grows atTop) :
    G.Every l (HasGap μ) ↔ EventualBound B.value := by
  constructor
  · intro h v ε p
    by_contra! q
    obtain ⟨φ,S,e,a,k⟩ := extracted d l q
    obtain ⟨H,i,j,z,⟨A⟩⟩ := a.euclidean.reconstruct
    have n := (B.exact_gap A).mp (h φ e S a H A) v
    exact (p.trans_le (ge_of_tendsto (B.converges e a v)
      (Eventually.of_forall fun n => (k n).le))).not_ge n
  intro h φ e S a H _ _ _ A
  refine (B.exact_gap A).mpr fun v => ?_
  by_contra! p
  obtain ⟨ε,q,b⟩ := exists_between p
  obtain ⟨j,c,m⟩ := ((B.converges e a v).eventually_const_lt b |>.and
    (e.tendsto_atTop.eventually (h v ε q))).exists
  exact c.not_ge m

end Grid

#print axioms Grid.Diagnostic.selected
#print axioms Grid.Diagnostic.every

end YMCS.Torus.WilsonLoop.Time
