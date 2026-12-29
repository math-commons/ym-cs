import LoopTimeTowerLaws
/-!
# Ordinary sequences matching any prescribed countable list of clover probes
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

structure Request where
  count : ℕ
  data : Plan count
  sites : Coordinates count
  distinct : Function.Injective data.pos
  tracks : InfiniteBox.Tracks data sites

namespace Request
variable (l : ℕ) (x : Request)

def finite (n : ℕ) := physical l x.data (sides (halfLength n))
def actual (i : Index) := clover l x.data x.sites i
def expected := plane l x.data

lemma meshwise (n : ℕ) (p : Clear x.data (sides (halfLength n))) :
    Tendsto (fun w => x.actual l (n,w)) BoxControl.fine (𝓝 (x.finite l n)) :=
  placed_limit l p (cube_limit n) (fun _ => rfl) (fun _ => rfl) x.tracks

def good (n : ℕ) (w : Mesh 1) :=
  Clear x.data (sides (halfLength n)) →
    dist (x.actual l (n,w)) (x.finite l n) ≤ 1/((n:ℝ)+1)

lemma frequent (n : ℕ) : ∀ᶠ w in BoxControl.fine, x.good l n w := by
  by_cases p : Clear x.data (sides (halfLength n))
  · exact (Metric.tendsto_nhds.mp (x.meshwise l n p) _ (by positivity)).mono fun _ h _ => h.le
  exact Eventually.of_forall fun _ k => (p k).elim

end Request

def Scheduled (l : ℕ) (R : ℕ → Request) (W : ℕ → Mesh 1) :=
  ∀ i, Tendsto (fun n => (R i).actual l (n,W n)) atTop (𝓝 ((R i).expected l))

theorem schedule (g : Replicas.Profile l P) (h : Fast (Stress.rect P) z d (pref d) μ)
    (x : 0 < d) (y : 0 < μ) (R : ℕ → Request) :
    ∃ W : ℕ → Mesh 1, Prepared atTop l μ id W ∧ Scheduled l R W := by
  have p (n : ℕ) : ∀ᶠ w in BoxControl.fine, ∀ i ∈ range (n+1), (R i).good l n w :=
    (eventually_all_finset _).mpr fun i _ => (R i).frequent l n
  obtain ⟨W,a,b⟩ := prepare g h x y (Eventually.of_forall p)
  refine ⟨W,a,fun i => ?_⟩
  have s : ThermalBound.Scalar l d := ⟨_,_,_,_,g,x,le_rfl,y,h⟩
  have e : Tendsto ((R i).finite l) atTop (𝓝 ((R i).expected l)) :=
    InfiniteBox.limit s (R i).distinct long_boxes
  refine e.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
  filter_upwards [b,cube_clear (R i).distinct,eventually_ge_atTop i] with n u k v
  rw [dist_comm]
  exact u i (Finset.mem_range.mpr (by omega)) k

theorem countable (s : ThermalBound.Scalar l r) (R : ℕ → Request) :
    ∃ (μ : ℝ) (W : ℕ → Mesh 1), 0 < μ ∧ InfiniteBox.Decay l μ ∧ Scheduled l R W ∧
      Prepared atTop l μ id W ∧ ∀ C : Choices id W, (series id W C).Every l (Grid.HasGap μ) := by
  obtain ⟨_,_,_,μ,g,x,_,y,h⟩ := s
  obtain ⟨W,a,b⟩ := schedule g h x y R
  exact ⟨μ,W,y,InfiniteBox.trace_decay g h x y,b,a,every a y⟩

end Bath

#print axioms Bath.Request.meshwise
#print axioms Bath.Request.frequent
#print axioms Bath.schedule
#print axioms Bath.countable

end YMCS.Torus.WilsonLoop.Time
