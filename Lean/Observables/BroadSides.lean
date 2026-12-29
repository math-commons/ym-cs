import AverageLift

/-!
# Widen spatial sides while retaining all previously admitted short sides
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Broad
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open LimitRank (side)
variable {κ K A D μ : ℝ} {σ : Spectrum F}

def Covers (σ : Spectrum F) (r : ℕ) (t κ K ε : ℝ) :=
  ∀ x ∈ Set.Icc κ (2*K), ∀ y ∈ Set.Icc κ (2*K), σ.value r t x y ≤ ε

lemma reach (p : 0 < κ) (h : κ ≤ 1) (k : degree r ≤ K)
    (j : 0 < r) (i : 0 < t) (o : 0 ≤ ε)
    (e : cost r * ε < 1) (c : Covers σ r t κ K ε)
    (a : x ∈ Set.Icc κ (2*K)) (b : y ∈ Set.Icc κ (4*K)) :
    σ.value r t x y ≤ cost r*ε ∧ σ.value r t y x ≤ cost r*ε := by
  have u := Set.Icc_subset_Icc h (le_refl (2*K))
  by_cases l : 1 ≤ y
  · exact ⟨col_reach σ k i (p.trans_le a.1) j o e
      (fun z hz => c z (u hz) x a) (fun z hz => c x a z (u hz)) ⟨l,b.2⟩,
      row_reach σ k i (p.trans_le a.1) j o e
      (fun z hz => c x a z (u hz)) (fun z hz => c z (u hz) x a) ⟨l,b.2⟩⟩
  have v : y ∈ Set.Icc κ (2*K) := ⟨b.1,by linarith [(degree_one r).trans k]⟩
  have w := le_mul_of_one_le_left o (cost_one r)
  exact ⟨(c x a y v).trans w,(c y v x a).trans w⟩

theorem grow (p : 0 < κ) (h : κ ≤ 1) (k : degree r ≤ K)
    (j : 0 < r) (i : 0 < t) (o : 0 ≤ ε)
    (e : cost r*(cost r*ε) < 1) (c : Covers σ r t κ K ε) :
    Covers σ r t κ (2*K) (cost r*(cost r*ε)) := by
  have w := mul_nonneg (cost_pos r).le o
  have f := le_mul_of_one_le_left w (cost_one r)
  have b {u v : ℝ} := reach (x:=u) (y:=v) p h k j i o (f.trans_lt e) c
  unfold Covers
  rw [show 2*(2*K) = 4*K by ring]
  intro x hx y hy
  by_cases l : 1 ≤ x
  · exact row_reach σ k i (p.trans_le hy.1) j w e
      (fun z hz => (b (u:=z) ⟨h.trans hz.1,hz.2⟩ hy).2)
      (fun z hz => (b (u:=z) ⟨h.trans hz.1,hz.2⟩ hy).1) ⟨l,hx.2⟩
  exact (b (u:=x) ⟨hx.1,by linarith [(degree_one r).trans k]⟩ hy).1.trans f

#print axioms reach
#print axioms grow

end YMCS.Five.Exterior.Broad
