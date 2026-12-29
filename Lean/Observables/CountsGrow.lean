import CountsPlane

/-!
# Double the range of integer widths with fixed lower endpoint
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

def Covers (β : ℝ) (k : ℤ) (r n t : ℕ) (ε : ℝ) :=
  ∀ x ∈ Set.Icc n (2*size r*t), ∀ y ∈ Set.Icc n (2*size r*t), score β k r t x y ≤ ε

lemma fee_pos (r : ℕ) : 0 < fee r := one_pos.trans_le (fee_one r)

lemma contains (r t : ℕ) : t ≤ 2*size r*t :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (size_pos r))

lemma reach (v : 0 ≤ β) (a : n ≤ t) (p : 2 ≤ t) (o : 0 ≤ ε)
    (e : fee r*ε < 1) (c : Covers β k r n t ε)
    (i : x ∈ Set.Icc n (2*size r*t)) (j : y ∈ Set.Icc n (4*size r*t)) :
    score β k r t x y ≤ fee r*ε ∧ score β k r t y x ≤ fee r*ε := by
  have u : Window r t ⊆ Set.Icc n (2*size r*t) :=
    Set.Icc_subset_Icc a (le_refl _)
  by_cases l : t ≤ y
  · exact ⟨vertical v p o e
      (fun z hz => c z (u hz) x i) (fun z hz => c x i z (u hz)) l j.2,
      horizontal v p o e
      (fun z hz => c x i z (u hz)) (fun z hz => c z (u hz) x i) l j.2⟩
  have b : y ∈ Set.Icc n (2*size r*t) := ⟨j.1,(le_of_not_ge l).trans (contains r t)⟩
  have w := le_mul_of_one_le_left o (fee_one r)
  exact ⟨(c x i y b).trans w,(c y b x i).trans w⟩

theorem grow (v : 0 ≤ β) (a : n ≤ t) (p : 2 ≤ t) (o : 0 ≤ ε)
    (e : fee r*(fee r*ε) < 1) (c : Covers β k r n t ε)
    (i : x ∈ Set.Icc n (4*size r*t)) (j : y ∈ Set.Icc n (4*size r*t)) :
    score β k r t x y ≤ fee r*(fee r*ε) := by
  have w := mul_nonneg (fee_pos r).le o
  have f := le_mul_of_one_le_left w (fee_one r)
  have b {u : ℕ} := reach (x:=u) (y:=y) v a p o (f.trans_lt e) c
  by_cases l : t ≤ x
  · exact horizontal v p w e
      (fun z hz => (b (u:=z) ⟨a.trans hz.1,hz.2⟩ j).2)
      (fun z hz => (b (u:=z) ⟨a.trans hz.1,hz.2⟩ j).1) l i.2
  exact (b (u:=x) ⟨i.1,(le_of_not_ge l).trans (contains r t)⟩ j).1.trans f

#print axioms fee_pos
#print axioms contains
#print axioms reach
#print axioms grow

end YMCS.Five.Exterior.Counts
