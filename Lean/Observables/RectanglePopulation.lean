import RectangleTransfer

/-!
# Small omitted population on one rectangle is sufficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

def Sufficient (r : ℕ) (A D ε : ℝ) :=
  ∀ {g₂ : ℝ} {k : ℤ} {P : Period → ℝ} {R x y : ℝ} {X : ℕ → ℝ},
    Candidate g₂ k P → 0 < g₂ → 0 < R → Fits A D x y →
    HeatList (fun t => box P R t x y) X → fraction X r 1 ≤ ε → Stable (Stress.rect P) r

lemma input (P : Period → ℝ) (R x y : ℝ) (r : ℕ) :
    score (fun t => box P (4*R) t (x/4) (y/4)) (r+1) (1/4) =
      degree r ^ (r+1) * probExterior (box P R) r (x,y) := by
  unfold score probExterior probMoment logPower
  simp only [degree,Nat.cast_add,Nat.cast_one,box,show 1/4*(4*R) = R by ring,
    show x/4*(4*R) = x*R by ring,show y/4*(4*R) = y*R by ring,one_mul,
    show ∀ i : ℕ, i*(1/4:ℝ)*(4*R) = i*R from fun _ => by ring]

lemma output (P : Period → ℝ) (R D : ℝ) (r : ℕ) :
    score (fun t => box P (4*R) t (4*(D/4)) (4*(D/4))) (r+1) (2*(D/4)) =
      seed (box P (4*(2*D*R))) (r+1) := by
  unfold seed score box
  simp only [show 1/4*(4*(2*D*R)) = 2*(D/4)*(4*R) by ring,
    show 1/2*(4*(2*D*R)) = 4*(D/4)*(4*R) by ring,
    show ∀ i : ℕ, i*(1/4:ℝ)*(4*(2*D*R)) = i*(2*(D/4))*(4*R) from fun _ => by ring]

theorem positive (q : 0 < r) (o : 1 < A) (u : A ≤ D) :
    ∃ ε > 0, Sufficient r A D ε := by
  obtain ⟨s,a,b⟩ := OneSquare.positive q
  have j : 0 < degree r ^ (r+1) := by unfold degree; positivity
  obtain ⟨δ,d,h⟩ := transfer (Nat.succ_pos r)
    (show 1/4 < A/4 by linarith) (show A/4 ≤ D/4 by linarith) (mul_pos j a)
  refine ⟨_,mul_pos (show 0 < (r.factorial:ℝ) by positivity) (div_pos d j),?_⟩
  intro g₂ k P R x y X v i l m w z
  have g := zero_lt_one.trans (o.trans_le u)
  have t : Fits (A/4) (D/4) (x/4) (y/4) := by
    obtain ⟨⟨b,c⟩,s,t⟩ := m
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have e := h _ (unpriced i v (mul_pos (by norm_num : (0:ℝ) < 4) l)) _ _ t (by
    rw [input]
    exact (le_div_iff₀' j).mp (le_of_mul_le_mul_left
      ((pop_upper (F:=box P R) (v:=(x,y)) w r).trans z) (by positivity)))
  rw [output,seed_physical] at e
  exact b.rank v i (by positivity : 0 < 2*D*R) (le_of_mul_le_mul_left e.le j)

#print axioms input
#print axioms output
#print axioms positive

end YMCS.Five.Exterior.OneSquare.Rectangle
