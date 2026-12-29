import LoopTimeModel
/-!
# Every finite list of absolute dates can be ordered into nonnegative waiting times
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

abbrev Sequence := List (ℝ≥0 × ℕ)

def record : Sequence → History
  | [] => empty
  | (t,i)::v => later t (History.mark i (record v))

lemma record_cons (t : ℝ≥0) (i : ℕ) (v : Sequence) :
    (record ((t,i)::v)).word = ((t:ℝ),i)::move (t:ℝ) (record v).word := by
  simp only [record,later,History.mark,put,move,retime_cons,zero_add]

lemma earliest (w : Tape ℝ) (u : w ≠ []) : ∃ x ∈ w, ∀ y ∈ w, x.1 ≤ y.1 := by
  obtain ⟨x,h⟩ := w.exists_mem_of_ne_nil u
  obtain ⟨y,b,c⟩ := w.toFinset.exists_min_image Prod.fst ⟨x,List.mem_toFinset.mpr h⟩
  exact ⟨y,List.mem_toFinset.mp b,fun t d => c t (List.mem_toFinset.mpr d)⟩

lemma origin_forward {x : ℝ × ℕ} {w : Tape ℝ} (h : ∀ y ∈ w, x.1 ≤ y.1) :
    ∀ t ∈ move (-x.1) w, 0 ≤ t.1 := by
  intro t b
  obtain ⟨y,g,rfl⟩ := List.mem_map.mp b
  change 0 ≤ y.1 + -x.1
  rw [← sub_eq_add_neg]
  exact sub_nonneg.mpr (h y g)

theorem chronology (x : History) : ∃ v : Sequence, (record v).word.Perm x.word := by
  obtain ⟨w,h⟩ := x
  change ∃ v : Sequence, (record v).word.Perm w
  generalize k : w.length = n
  induction n generalizing w with
  | zero =>
    have e := List.length_eq_zero_iff.mp k
    exact ⟨[],e ▸ List.Perm.nil⟩
  | succ n ih =>
    obtain ⟨p,u,e⟩ := earliest w (by intro d; simp [d] at k)
    let t : ℝ≥0 := ⟨p.1,h p u⟩
    obtain ⟨a,b,f⟩ := List.append_of_mem u
    have m : (p::(a++b)).Perm w := f ▸ List.perm_middle.symm
    have s (y) (g : y ∈ a++b) : p.1 ≤ y.1 := e y (m.subset (List.mem_cons_of_mem _ g))
    have j : (move (-p.1) (a++b)).length = n := by
      rw [← m.length_eq,List.length_cons] at k
      simp only [move,retime,List.length_map]
      omega
    obtain ⟨v,r⟩ := ih _ (origin_forward s) j
    refine ⟨(t,p.2)::v,?_⟩
    rw [record_cons]
    apply List.Perm.trans _ m
    apply List.Perm.cons
    have i : (move p.1 (record v).word).Perm (move p.1 (move (-p.1) (a++b))) := r.map _
    rwa [move_move,neg_add_cancel,move_zero] at i

theorem ordered (w : Tape ℝ) :
    ∃ (t : ℝ) (v : Sequence), (record v).word.Perm (move t w) := by
  by_cases h : w = []
  · subst w
    exact ⟨0,[],List.Perm.nil⟩
  obtain ⟨p,_,e⟩ := earliest w h
  exact ⟨-p.1,chronology ⟨_,origin_forward e⟩⟩

#print axioms record_cons
#print axioms earliest
#print axioms origin_forward
#print axioms chronology
#print axioms ordered

end YMCS.Torus.WilsonLoop.Time
