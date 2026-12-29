import LoopTimeSplit
/-!
# Moving one entire contact group through a vanishing physical time displacement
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

lemma isolate (w : Tape ℝ) (t : ℝ) :
    ∃ a b, a < t ∧ t < b ∧
      (∀ x ∈ w, x.1 < t → x.1 < a) ∧ (∀ x ∈ w, t < x.1 → b < x.1) := by
  induction w with
  | nil => exact ⟨t-1,t+1,by linarith,by linarith,by simp,by simp⟩
  | cons x w ih =>
    obtain ⟨a,b,h,k,l,r⟩ := ih
    rcases lt_trichotomy x.1 t with e|e|e
    · obtain ⟨c,m,n⟩ := exists_between (max_lt h e)
      refine ⟨c,b,n,k,?_,?_⟩
      · intro y u v
        rcases List.mem_cons.mp u with rfl|p
        · exact (le_max_right _ _).trans_lt m
        exact (l y p v).trans ((le_max_left _ _).trans_lt m)
      intro y u v
      rcases List.mem_cons.mp u with rfl|p
      · exact (not_lt_of_ge e.le v).elim
      exact r y p v
    · refine ⟨a,b,h,k,?_,?_⟩
      · intro y u v
        rcases List.mem_cons.mp u with rfl|p
        · exact (e.not_lt v).elim
        exact l y p v
      intro y u v
      rcases List.mem_cons.mp u with rfl|p
      · exact (e.not_gt v).elim
      exact r y p v
    obtain ⟨c,m,n⟩ := exists_between (lt_min k e)
    refine ⟨a,c,h,m,?_,?_⟩
    · intro y u v
      rcases List.mem_cons.mp u with rfl|p
      · exact (not_lt_of_ge e.le v).elim
      exact l y p v
    intro y u v
    rcases List.mem_cons.mp u with rfl|p
    · exact n.trans_le (min_le_right _ _)
    exact (n.trans_le (min_le_left _ _)).trans (r y p v)

def replace (p q : I → ℝ → ℤ) (t : ℝ) (j : I) (u : ℝ) :=
  if u = t then q j u else p j u

lemma Tracks.replace (a : G.Tracks f p w) (b : G.Tracks f q w) (t : ℝ) :
    G.Tracks f (Grid.replace p q t) w := by
  intro x h
  by_cases k : x.1 = t
  · simp only [Grid.replace,if_pos k]
    exact b x h
  simp only [Grid.replace,if_neg k]
  exact a x h

lemma clock_triangle {r : I → ℝ → ℤ} (l : ℕ)
    (a : Tendsto (fun j => G.sample l q w j - G.sample l p w j) f (𝓝 0))
    (b : Tendsto (fun j => G.sample l r w j - G.sample l q w j) f (𝓝 0)) :
    Tendsto (fun j => G.sample l r w j - G.sample l p w j) f (𝓝 0) := by
  simpa only [sub_add_sub_cancel,zero_add] using b.add a

lemma contact_motion (d : G.Grows f) (l : ℕ) (a : G.Tracks f p w) (b : G.Tracks f q w)
    {x : ℝ × ℕ} (h : x ∈ w) :
    Tendsto (fun j => G.sample l (replace p q x.1) w j - G.sample l p w j) f (𝓝 0) := by
  obtain ⟨r,s,h₁,h₂,u,v⟩ := isolate w x.1
  let z := fun j => q j x.1 - p j x.1
  have m : G.At f z 0 := by simpa only [sub_self] using (b x h).sub (a x h)
  let P := fun t => x.1 ≤ t
  let Q := fun t => x.1 < t
  have y : G.At f (fun j => -z j) 0 := by simpa only [neg_zero] using m.neg
  have e : advance (advance p z P) (fun j => -z j) Q = replace p q x.1 := by
    funext j t
    rcases lt_trichotomy t x.1 with g|rfl|g
    · simp [advance,replace,P,Q,g.ne,g.not_ge,g.not_gt]
    · simp [advance,replace,P,Q,z]
    simp [advance,replace,P,Q,g.ne',g.le,g]
  rw [← e]
  exact clock_triangle l
    (half_motion d l a m P r (fun y k t => u y k (lt_of_not_ge t)) (fun _ _ t => h₁.trans_le t))
    (half_motion d l (a.advance m P) y Q s (fun _ _ t => (le_of_not_gt t).trans_lt h₂) v)

end Grid

#print axioms Grid.isolate
#print axioms Grid.Tracks.replace
#print axioms Grid.clock_triangle
#print axioms Grid.contact_motion

end YMCS.Torus.WilsonLoop.Time
