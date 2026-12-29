import LoopTimeWeakWords
/-!
# Clocks anchored at time zero and their reflected correlations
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

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

open History

def Aligned (G : Grid I) (f : Filter I) (X : Film I) (x : History) : Prop :=
  ∃ p : I → ℝ → ℤ, (∀ j, p j 0 = 0) ∧ (∀ t, G.At f (fun j => p j t) t) ∧
    ∀ j, X j = retime (p j) x.word

variable {X : Film I} {x : History}

lemma Grows.aligned_nil (d : G.Grows f) : G.Aligned f (fun _ => []) empty :=
  ⟨G.symClock,G.symClock_zero,d.odd_at,fun _ => rfl⟩

lemma Aligned.insert (h : G.Aligned f X x) (i : ℕ) :
    G.Aligned f (fun j => put i (X j)) (History.mark i x) := by
  obtain ⟨p,a,b,c⟩ := h
  refine ⟨p,a,b,fun j => ?_⟩
  simp only [History.mark,put,retime_cons,c,a]

lemma Aligned.shift (h : G.Aligned f X x) {s : ℝ≥0} (p : 0 < s) (a : G.At f z s) :
    G.Aligned f (fun j => move (z j) (X j)) (later s x) := by
  obtain ⟨q,_,b,c⟩ := h
  let k := fun j t => if t = 0 then (0:ℤ) else q j (t-s) + z j
  refine ⟨k,fun _ => if_pos rfl,?_,?_⟩
  · intro t
    by_cases e : t = 0
    · simp only [k,e,if_pos]
      exact G.at_zero f
    simp only [k,if_neg e]
    simpa only [sub_add_cancel] using (b (t-s)).add a
  intro j
  simp only [c,later,move,retime_retime]
  apply retime_congr
  intro u r
  rw [show k j (u.1+s) = _ from if_neg
    (add_pos_of_nonneg_of_pos (x.forward u r) (NNReal.coe_pos.mpr p)).ne',add_sub_cancel_right]

lemma Aligned.visible (h : G.Aligned f X x) (d : G.Grows f) : G.Visible f X := by
  obtain ⟨p,a,b,c⟩ := h
  intro r s g q
  have u : ∀ᶠ j in f, ∀ v ∈ x.word,
      0 ≤ p j v.1 + r j ∧ p j v.1+r j+(p j v.1+r j) < ((G.box j 2).val:ℤ) := by
    refine (eventually_all_finset x.word.toFinset).mpr ?_ |>.mono fun j e v k =>
      e v (List.mem_toFinset.mpr k)
    intro v m
    have p₁ := b v.1
    have e : ∀ᶠ j in f, 0 ≤ p j v.1 := by
      rcases (x.forward _ (List.mem_toFinset.mp m)).eq_or_lt with k|k
      · exact Eventually.of_forall fun j => by rw [← k,a]
      exact (d.positive p₁ k).mono fun _ z => z.le
    filter_upwards [e,q,((p₁.add g).add (p₁.add g)).period_lt d] with _ i k m
    exact ⟨add_nonneg i k,m⟩
  filter_upwards [u] with j p v m
  rw [c,move,retime_retime] at m
  obtain ⟨y,e,rfl⟩ := List.mem_map.mp m
  exact p y e

lemma Aligned.limit (h : G.Aligned f X x) (a : G.HasLimit f l S) :
    Tendsto (fun j => moment (G.beta j) l (G.loops j) (X j)) f (𝓝 (S x.word)) := by
  obtain ⟨p,_,b,c⟩ := h
  have k : G.Tracks f p x.word := fun _ _ => b _
  exact (a.sample k).congr fun j => congrArg (moment _ _ _) (c j).symm

end Grid

#print axioms Grid.Grows.aligned_nil
#print axioms Grid.Aligned.insert
#print axioms Grid.Aligned.shift
#print axioms Grid.Aligned.visible
#print axioms Grid.Aligned.limit

end YMCS.Torus.WilsonLoop.Time
