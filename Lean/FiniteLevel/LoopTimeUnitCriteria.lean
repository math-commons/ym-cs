import LoopTimeUnitLimit
/-!
# A finite one-link Poincaré criterion for an active gapped Wilson limit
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

def Consistent (G : Grid ℕ) (l : ℕ) (D : RowsAt ℕ) : Prop :=
  ∀ {φ : ℕ → ℕ} {S : Data}, StrictMono φ → (G.along φ).HasLimit atTop l S →
    (G.along φ).RowLimit atTop S (D ∘ φ)

lemma raw_consistent (G : Grid ℕ) (l : ℕ) : G.Consistent l (G.rowsAt l) :=
  fun _ a => a.row_limit

lemma cutoff_consistent {m : ℕ} (b : Tendsto G.beta atTop atTop)
    (c : ∀ᶠ j in atTop, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) :
    G.Consistent l (G.cutoffRows l m) := by
  intro φ _ e a
  exact a.cutoff_row_limit (b.comp e.tendsto_atTop) (e.tendsto_atTop.eventually c)

/-- A fixed active trial and arbitrarily fine rows meeting any finite test up to positive tolerance. -/
def SlabPass (G : Grid ℕ) (D : RowsAt ℕ) (μ : ℝ) : Prop :=
  ∃ (a : TestWord) (c : ℝ), 0 < c ∧ ∀ (F : Finset TestWord) (ε : ℝ), 0 < ε →
    ∃ᶠ j in atTop, c ≤ G.sizeAt D a j ∧ ∀ v ∈ F, G.excess D μ v j ≤ ε

lemma Consistent.size {φ : ℕ → ℕ} (r : G.Consistent l D) (e : StrictMono φ)
    (a : (G.along φ).HasLimit atTop l S) (v : TestWord) :
    Tendsto (G.sizeAt D v ∘ φ) atTop (𝓝 (trialSize S v 0)) :=
  (r e a).size v

lemma Consistent.excess {φ : ℕ → ℕ} (r : G.Consistent l D) (e : StrictMono φ)
    (a : (G.along φ).HasLimit atTop l S) (v : TestWord) (μ : ℝ) :
    Tendsto (G.excess D μ v ∘ φ) atTop (𝓝 (deficit μ S v)) :=
  (r e a).excess v μ

theorem SlabPass.construct (h : G.SlabPass D μ) (d : G.Grows atTop) (r : G.Consistent l D) :
    G.GappedLimit l μ := by
  obtain ⟨a,c,p,u⟩ := h
  obtain ⟨φ,z,S,Q,k,y,g,e⟩ := choose_rows d l
    (fun n => u (tests n) (1 / ((n:ℝ)+1)) (by positivity))
  obtain ⟨H,i,j,f,⟨A⟩⟩ := g.euclidean.reconstruct
  refine ⟨φ,Q,S,H,i,j,f,A,k,g,A.slab_active.mpr ⟨a,p.trans_le ?_⟩,(A.slab_gap μ).mpr ?_⟩
  · exact ge_of_tendsto (Consistent.size r k.1 g a) (Eventually.of_forall fun n => (e n).1)
  intro v
  refine le_of_tendsto_of_tendsto (Consistent.excess r k.1 g v μ)
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp y.tendsto_atTop) ?_
  filter_upwards [y.tendsto_atTop.eventually (tests_exhaust v)] with n q
  exact (e n).2 _ q

theorem GappedLimit.slab (h : G.GappedLimit l μ) (r : G.Consistent l D) :
    G.SlabPass D μ := by
  obtain ⟨φ,_,S,H,i,j,f,A,k,g,u,p⟩ := h
  obtain ⟨v,a⟩ := A.slab_active.mp u
  obtain ⟨c,m,b⟩ := exists_between a
  refine ⟨v,c,m,fun F ε q => k.1.tendsto_atTop.frequently (Eventually.frequently ?_)⟩
  refine (((Consistent.size r k.1 g v).eventually_const_lt b).mono
    fun _ h => h.le).and ?_
  exact (eventually_all_finset F).mpr fun w _ =>
    ((Consistent.excess r k.1 g w μ).eventually_lt_const
      (((A.slab_gap μ).mp p w).trans_lt q)).mono fun _ h => h.le

theorem slab_criterion (d : G.Grows atTop) (r : G.Consistent l D) :
    G.SlabPass D μ ↔ G.GappedLimit l μ :=
  ⟨fun h => h.construct d r,fun h => h.slab r⟩

theorem slab_uncut (d : G.Grows atTop) :
    G.SlabPass (G.rowsAt l) μ ↔ G.GappedLimit l μ :=
  slab_criterion d (G.raw_consistent l)

theorem slab_cutoff {m : ℕ} (d : G.Grows atTop) (b : Tendsto G.beta atTop atTop)
    (c : ∀ᶠ j in atTop, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) :
    G.SlabPass (G.cutoffRows l m) μ ↔ G.GappedLimit l μ :=
  slab_criterion d (cutoff_consistent b c)

end Grid

#print axioms Grid.raw_consistent
#print axioms Grid.cutoff_consistent
#print axioms Grid.Consistent.size
#print axioms Grid.Consistent.excess
#print axioms Grid.SlabPass.construct
#print axioms Grid.GappedLimit.slab
#print axioms Grid.slab_criterion
#print axioms Grid.slab_uncut
#print axioms Grid.slab_cutoff

end YMCS.Torus.WilsonLoop.Time
