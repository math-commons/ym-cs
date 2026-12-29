import ThinTest

/-!
# A universal fixed margin and a scale-free test for the clover sector
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

theorem scalar_exact (o : 0 < r) (j : (r:ℝ) < C) (v : C < (r:ℝ)+1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l : ℕ, ∀ S : ℝ, 0 < S →
      (Two 1 l S t C ↔ ThermalBound.Scalar l r) := by
  filter_upwards [exact_test o j v] with t p
  intro l S i
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (p a one_pos i).trans (AlongTime.Window.standard_iff a)

theorem frequent (o : 0 < r) (j : (r:ℝ) < C) (v : C < (r:ℝ)+1) (l : ℕ) (i : 0 < S) :
    (∃ᶠ t : ℝ in 𝓝[>] 0, Two 1 l S t C) ↔ ThermalBound.Scalar l r := by
  have e := scalar_exact o j v
  constructor
  · intro b
    obtain ⟨_,u,p⟩ := (b.and_eventually e).exists
    exact (p l S i).mp u
  intro b
  exact (e.mono fun _ p => (p l S i).mpr b).frequently

theorem finite (l : ℕ) (i : 0 < S) :
    (∃ C, ∃ᶠ t : ℝ in 𝓝[>] 0, Two 1 l S t C) ↔ ∃ r, ThermalBound.Scalar l r := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨r,p⟩ := exists_nat_gt C
    let d := r+1
    have u : C < (d:ℝ) := by unfold d;push_cast;linarith
    refine ⟨d,(frequent (Nat.succ_pos _) (show (d:ℝ)<d+1/2 by linarith)
      (by linarith) l i).mp ?_⟩
    refine h.mono fun t b => ?_
    obtain ⟨R,x,y⟩ := b
    exact ⟨_,x,y.mono fun _ z => le_trans z (by linarith)⟩
  rintro ⟨r,h⟩
  have o : 0 < r := by obtain ⟨_,_,_,_,_,a,b,_⟩ := h; exact a.trans_le b
  exact ⟨_,(frequent o (show (r:ℝ)<r+1/2 by linarith) (by linarith) l i).mpr h⟩

theorem clovers (o : 0 < r) (l : ℕ) (i : 0 < S)
    (v : ∃ᶠ t : ℝ in 𝓝[>] 0, Two 1 l S t (r+1/2)) :
    ThermalBound.Scalar l r ∧ InfiniteBox.Constructed l ∧
      (InfiniteBox.Survives l ↔ 0 < InfiniteBox.Elementary.score l) := by
  have y := (frequent o (show (r:ℝ)<r+1/2 by linarith) (by linarith) l i).mp v
  exact ⟨y,InfiniteBox.construct y,InfiniteBox.Elementary.three_iff y⟩

#print axioms scalar_exact
#print axioms frequent
#print axioms finite
#print axioms clovers

end YMCS.Five.Exterior.OneSquare.Thin
