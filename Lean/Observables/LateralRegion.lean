import LateralStep

/-!
# Double both spatial ranges at fixed temperature, including their old lower endpoints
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

variable {v w : ℕ}

def RangeBound (β : ℝ) (k : ℤ) (r n t K : ℕ) (ε : ℝ) :=
  ∀ x ∈ Set.Icc n (2*size r*K), ∀ y ∈ Set.Icc n (2*size r*K), score β k r t x y ≤ ε

lemma side_reach (v : 0 ≤ β) (a : n ≤ t) (p : 2 ≤ t) (f₀ : t ≤ K) (o : 0 ≤ ε)
    (e : fee r*ε < 1) (c : RangeBound β k r n t K ε)
    (i : x ∈ Set.Icc n (2*size r*K)) (j : y ∈ Set.Icc n (4*size r*K)) :
    score β k r t x y ≤ fee r*ε ∧ score β k r t y x ≤ fee r*ε := by
  have u : Set.Icc t (2*size r*K) ⊆ Set.Icc n (2*size r*K) :=
    Set.Icc_subset_Icc a (le_refl _)
  by_cases l : t ≤ y
  · exact ⟨side_y v p f₀ o e
      (fun z hz => c z (u hz) x i) (fun z hz => c x i z (u hz)) l j.2,
      side_x v p f₀ o e
      (fun z hz => c x i z (u hz)) (fun z hz => c z (u hz) x i) l j.2⟩
  have b : y ∈ Set.Icc n (2*size r*K) := ⟨j.1,(le_of_not_ge l).trans (f₀.trans (contains r K))⟩
  have w := le_mul_of_one_le_left o (fee_one r)
  exact ⟨(c x i y b).trans w,(c y b x i).trans w⟩

theorem side_grow (v : 0 ≤ β) (a : n ≤ t) (p : 2 ≤ t) (f₀ : t ≤ K) (o : 0 ≤ ε)
    (e : fee r*(fee r*ε) < 1) (c : RangeBound β k r n t K ε)
    (i : x ∈ Set.Icc n (4*size r*K)) (j : y ∈ Set.Icc n (4*size r*K)) :
    score β k r t x y ≤ fee r*(fee r*ε) := by
  have w := mul_nonneg (fee_pos r).le o
  have f := le_mul_of_one_le_left w (fee_one r)
  have b {u : ℕ} := side_reach (x:=u) (y:=y) v a p f₀ o (f.trans_lt e) c
  by_cases l : t ≤ x
  · exact side_x v p f₀ w e
      (fun z hz => (b (u:=z) ⟨a.trans hz.1,hz.2⟩ j).2)
      (fun z hz => (b (u:=z) ⟨a.trans hz.1,hz.2⟩ j).1) l i.2
  exact (b (u:=x) ⟨i.1,(le_of_not_ge l).trans (f₀.trans (contains r K))⟩ j).1.trans f


theorem lateral (v : 0 ≤ β) (a : n ≤ t) (p : 2 ≤ t) (o : 0 ≤ ε)
    (c : Covers β k r n t ε) (j : ℕ) (e : (fee r ^ 2)^j * ε < 1) :
    RangeBound β k r n t (2^j*t) ((fee r ^ 2)^j * ε) := by
  induction j with
  | zero => simpa only [pow_zero,one_mul] using (show RangeBound β k r n t t ε from c)
  | succ j ih =>
    have w : 0 ≤ (fee r ^ 2)^j * ε := by positivity
    have b : (fee r ^ 2)^j * ε < 1 := by
      rw [pow_succ',mul_assoc] at e
      exact (le_mul_of_one_le_left w (one_le_pow₀ (fee_one r))).trans_lt e
    have f : (fee r ^ 2)^(j+1) * ε = fee r * (fee r * ((fee r ^ 2)^j * ε)) := by ring
    rw [f] at e ⊢
    intro x hx y hy
    have z : 2*size r*(2^(j+1)*t) = 4*size r*(2^j*t) := by ring
    rw [z] at hx hy
    exact side_grow v a p (Nat.le_mul_of_pos_left _ (by positivity)) w e (ih b) hx hy

#print axioms side_reach
#print axioms side_grow
#print axioms lateral

end YMCS.Five.Exterior.Counts
