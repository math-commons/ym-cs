import LoopTimeBathActive
/-!
# Taking the mesh limit first with one common iterated filter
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

abbrev Index := ℕ × Mesh 1

def tower : Filter Index := atTop.curry BoxControl.fine

instance live : tower.NeBot := by
  haveI := BoxControl.fine_live
  rw [← frequently_true_iff_neBot]
  exact (frequently_curry_iff (fun _ : Index => True)).mpr
    (Eventually.of_forall fun _ => (Eventually.of_forall fun _ => trivial).frequently).frequently

lemma first : Tendsto Prod.fst tower atTop :=
  tendsto_fst.mono_left curry_le_prod

lemma second : Tendsto Prod.snd tower BoxControl.fine :=
  tendsto_snd.mono_left curry_le_prod

lemma iter_limit {α : Type} [PseudoMetricSpace α] {u : Index → α} {v : ℕ → α} {x : α}
    (p : ∀ᶠ n in atTop, Tendsto (fun w => u (n,w)) BoxControl.fine (𝓝 (v n)))
    (q : Tendsto v atTop (𝓝 x)) : Tendsto u tower (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  refine eventually_curry_iff.mpr ?_
  filter_upwards [p,Metric.tendsto_nhds.mp q (ε/2) (by positivity)] with n a b
  filter_upwards [Metric.tendsto_nhds.mp a (ε/2) (by positivity)] with w c
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add c b).trans_eq (add_halves ε))

lemma tower_budget (g : Replicas.Profile l P) (h : Fast (Stress.rect P) z d (pref d) μ)
    (x : 0 < d) (y : 0 < μ) {f : Filter Index} (u : f ≤ tower) :
    Prepared f l μ Prod.fst Prod.snd := by
  obtain ⟨B,b⟩ := budget g h x y
  refine ⟨first.mono_left u,BoxControl.shrinks.comp (second.mono_left u),B,?_⟩
  exact Eventually.filter_mono u (eventually_curry_iff.mpr b)

lemma tower_scalar (s : ThermalBound.Scalar l r) :
    ∃ μ, 0 < μ ∧ InfiniteBox.Decay l μ ∧
    ∀ {f : Filter Index}, f ≤ tower → Prepared f l μ Prod.fst Prod.snd := by
  obtain ⟨_,_,_,μ,g,x,_,y,h⟩ := s
  exact ⟨μ,y,InfiniteBox.trace_decay g h x y,tower_budget g h x y⟩

end Bath

#print axioms Bath.live
#print axioms Bath.first
#print axioms Bath.second
#print axioms Bath.iter_limit
#print axioms Bath.tower_budget
#print axioms Bath.tower_scalar

end YMCS.Torus.WilsonLoop.Time
