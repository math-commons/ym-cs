import LoopTimeRoom
/-!
# Changing the sampling clock on one side of a cut through a vacant interval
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

def advance (p : I → ℝ → ℤ) (z : I → ℤ) (P : ℝ → Prop) (j : I) (t : ℝ) : ℤ :=
  if P t then p j t + z j else p j t

def before (P : ℝ → Prop) (w : Tape ℝ) := w.filter fun x => !(decide (P x.1))
def after (P : ℝ → Prop) (w : Tape ℝ) := w.filter fun x => decide (P x.1)

lemma before_mem (P : ℝ → Prop) (x : ℝ × ℕ) :
    x ∈ before P w ↔ x ∈ w ∧ ¬ P x.1 := by simp [before]

lemma after_mem (P : ℝ → Prop) (x : ℝ × ℕ) :
    x ∈ after P w ↔ x ∈ w ∧ P x.1 := by simp [after]

lemma split_perm (P : ℝ → Prop) (w : Tape ℝ) :
    (before P w ++ after P w).Perm w :=
  (List.perm_append_comm).trans (List.filter_append_perm (fun x : ℝ × ℕ => decide (P x.1)) _)

lemma Tracks.advance (a : G.Tracks f p w) (s : G.At f z 0) (P : ℝ → Prop) :
    G.Tracks f (Grid.advance p z P) w := by
  intro x h
  by_cases b : P x.1
  · simp only [Grid.advance,if_pos b]
    simpa only [add_zero] using (a x h).add s
  simp only [Grid.advance,if_neg b]
  exact a x h

lemma sample_perm (G : Grid I) (l : ℕ) (p : I → ℝ → ℤ) (h : u.Perm v) (j : I) :
    G.sample l p u j = G.sample l p v j := by
  unfold sample moment
  exact congrArg (expectation _ _) (funext fun U =>
    List.Perm.prod_eq (((h.map _).map _).map _))

lemma split_sample (G : Grid I) (l : ℕ) (p : I → ℝ → ℤ) (z : I → ℤ) (P : ℝ → Prop)
    (w : Tape ℝ) (c : ℤ) (j : I) :
    G.sample l (advance p z P) w j =
      pair (G.beta j) l (G.loops j) (retime (fun x => c - p j x) (before P w))
        (move (z j) (retime (fun x => p j x - c) (after P w))) := by
  rw [← sample_perm _ _ _ (split_perm P w)]
  unfold sample pair
  rw [← moment_move _ _ _ (-c),retime_append,move_append]
  simp only [move,reverse,retime_retime]
  apply congrArg (moment _ _ _)
  refine congrArg₂ (· ++ ·) (retime_congr ?_) (retime_congr ?_)
  · intro x hx
    rw [advance,if_neg ((before_mem P x).mp hx).2]
    abel
  intro x hx
  rw [advance,if_pos ((after_mem P x).mp hx).2]
  abel

theorem half_motion (d : G.Grows f) (l : ℕ) (a : G.Tracks f p w) (s : G.At f z 0)
    (P : ℝ → Prop) (t : ℝ)
    (x : ∀ y ∈ w, ¬ P y.1 → y.1 < t) (y : ∀ y ∈ w, P y.1 → t < y.1) :
    Tendsto (fun j => G.sample l (advance p z P) w j - G.sample l p w j) f (𝓝 0) := by
  let c := fun j => G.round j t
  have g : G.At f c t := d.rounded _ tendsto_const_nhds
  have m : G.Forward f (fun j u => c j - p j u) (before P w) := by
    intro e h
    obtain ⟨b,h⟩ := (before_mem P e).mp h
    exact ⟨_,sub_pos.mpr (x e b h),g.sub (a e b)⟩
  have n : G.Forward f (fun j u => p j u - c j) (after P w) := by
    intro e h
    obtain ⟨b,h⟩ := (after_mem P e).mp h
    exact ⟨_,sub_pos.mpr (y e b h),(a e b).sub g⟩
  refine (motion d l m n s).congr fun j => ?_
  have h := split_sample G l p (fun _ => 0) P w (c j) j
  have k : advance p (fun _ => 0) P = p := by funext i v; simp [advance]
  rw [k,move_zero] at h
  rw [split_sample _ _ _ _ _ _ (c j),h]

end Grid

#print axioms Grid.before_mem
#print axioms Grid.after_mem
#print axioms Grid.split_perm
#print axioms Grid.Tracks.advance
#print axioms Grid.sample_perm
#print axioms Grid.split_sample
#print axioms Grid.half_motion

end YMCS.Torus.WilsonLoop.Time
