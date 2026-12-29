import SignedFiveCellUnion
/-! A cut just after sufficient unused capacity on a periodic row. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {ι : Type} {S A B : Finset ι} {u : ι → ℕ} {w s d y a b n j : ℕ}

def early (S : Finset ι) (u : ι → ℕ) (y : ℕ) := S.filter (fun x => u x < y)

def late (S : Finset ι) (u : ι → ℕ) (y : ℕ) := S.filter (fun x => y ≤ u x)

lemma partition_size (S : Finset ι) (u : ι → ℕ) (y : ℕ) :
    (early S u y).card + (late S u y).card = S.card := by
  simpa only [early,late,not_lt] using card_filter_add_card_filter_not (s:=S) (fun x => u x < y)

def FitsRow (S : Finset ι) (u : ι → ℕ) (w d : ℕ) :=
  ∀ y ≤ d, w*(late S u y).card + y ≤ d

def turnAt (s j x : ℕ) := if j ≤ x then x-j else x+s-j

lemma first_min (s : ℕ) (F : ℕ → ℕ) :
    ∃ j ≤ s, (∀ x ≤ s, F j ≤ F x) ∧ ∀ x < j, F j < F x := by
  let T := range (s+1)
  obtain ⟨m,p,v⟩ := exists_min_image T F (by exact ⟨0,mem_range.mpr (by omega)⟩)
  have u : (T.filter (fun x => F x = F m)).Nonempty := ⟨m,mem_filter.mpr ⟨p,rfl⟩⟩
  obtain ⟨j,a,t⟩ := exists_min_image _ id u
  obtain ⟨b,e⟩ := mem_filter.mp a
  have h : j ≤ s := Nat.le_of_lt_succ (mem_range.mp b)
  refine ⟨j,h,fun x l => e.le.trans (v _ (mem_range.mpr (by omega))),?_⟩
  intro x l
  have f : x ∈ T := mem_range.mpr (by omega)
  refine lt_of_le_of_ne (e.le.trans (v x f)) fun q => ?_
  exact (not_le.mpr l) (t x (mem_filter.mpr ⟨f,q.symm.trans e⟩))

def score (S : Finset ι) (u : ι → ℕ) (w s j : ℕ) :=
  w*(early S u j).card + (s-j)

end YMCS.Marked.Shell.LocalPhase
end
