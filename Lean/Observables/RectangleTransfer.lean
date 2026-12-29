import RectangleMove

/-!
# One tolerance for a compact family of spatial rectangles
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

theorem Block.scores (h : Block U G p A D v v')
    (b : (∀ i, v i ≤ v' i) ∨ (∀ i, v' i ≤ v i)) :
    Tendsto (fun i => score (fun t => G i t (4*D) (4*D)) p (2*D))
      (U:Filter ι) (𝓝 0) := by
  have f := h.square b 1 (by norm_num)
  rw [one_mul] at f
  have z := f.const_mul ((p:ℝ)^p)
  rw [mul_zero] at z
  have l := h.pos
  have a : 0 < 4*D := by positivity
  have y : 0 < 2*D := by positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun i => score_nn ((h.trace i).lists a a).choose_spec y p)
    (fun i => score_le (h.trace i) y a a p)

def Fits (A D x y : ℝ) := x ∈ Set.Icc A D ∧ y ∈ Set.Icc A D

theorem oriented (q : 0 < p) (o : 1/4 < A) (u : A ≤ D) (e : 0 < ε) (k : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, Trace F → ∀ x y, Fits A D x y → (if k then x ≤ y else y ≤ x) →
      score (fun t => F t x y) p (1/4) ≤ δ →
      score (fun t => F t (4*D) (4*D)) p (2*D) < ε := by
  by_contra! h
  let v : ℕ → ℝ := fun n => 1/((n:ℝ)+2)
  have c (n) : 0 < v n := by unfold v; positivity
  have b : Tendsto v atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => show (n:ℝ) ≤ n+2 by linarith) tendsto_natCast_atTop_atTop)
  choose G a x y i j l z using fun n => h _ (c n)
  let W := Ultrafilter.of (atTop:Filter ℕ)
  have f : Block W G p A D x y := by
    refine ⟨a,o,u,fun n => (i n).1,fun n => (i n).2,q,fun n => (l n).trans_lt ?_,?_⟩
    · exact (div_lt_one (by positivity : (0:ℝ) < (n:ℝ)+2)).mpr (by linarith)
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
      ?_ l).mono_left (Ultrafilter.of_le _)
    have r := lt_trans (by norm_num : (0:ℝ) < 1/4) o
    exact fun n => score_nn ((a n).lists (r.trans_le (i n).1.1)
      (r.trans_le (i n).2.1)).choose_spec (by norm_num) p
  apply e.not_ge (ge_of_tendsto' (f.scores ?_) z)
  cases k
  · right
    simpa using j
  left
  simpa using j

theorem transfer (q : 0 < p) (o : 1/4 < A) (u : A ≤ D) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F, Trace F → ∀ x y, Fits A D x y →
      score (fun t => F t x y) p (1/4) ≤ δ →
      score (fun t => F t (4*D) (4*D)) p (2*D) < ε := by
  obtain ⟨s,a,b⟩ := oriented q o u e true
  obtain ⟨t,c,d⟩ := oriented q o u e false
  refine ⟨min s t,lt_min a c,fun F f x y h g => ?_⟩
  rcases le_total x y with k|k
  · exact b F f x y h (by simpa using k) ((le_min_iff.mp g).1)
  exact d F f x y h (by simpa using k) ((le_min_iff.mp g).2)

#print axioms Block.scores
#print axioms oriented
#print axioms transfer

end YMCS.Five.Exterior.OneSquare.Rectangle
