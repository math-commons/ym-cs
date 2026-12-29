import CrossTraceIntegral

/-!
# Passing the crossing inequality along arbitrary common limits
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.CrossTrace
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}

def Cross (ρ : ℝ) (E A B C D : Grid m) : Prop :=
  2*(∑ i, ∑ j, E i j).re ≤ ρ*(matchSum A B + matchSum C D)

variable {α : Type} {L : Filter α} {A B C D E : Grid m} {ρ : ℝ}
  {A' B' C' D' E' : α → Grid m} {ρ' : α → ℝ}

def Tracks (L : Filter α) (A' : α → Grid m) (A : Grid m) :=
  ∀ i j, Tendsto (fun x => A' x i j) L (𝓝 (A i j))

lemma Tracks.pairs (p : Tracks L A' A) (q : Tracks L B' B) :
    Tendsto (fun x => matchSum (A' x) (B' x)) L (𝓝 (matchSum A B)) :=
  (Complex.continuous_re.tendsto _).comp
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (p i j).mul ((Complex.continuous_conj.tendsto _).comp (q i j)))

lemma Cross.limit [L.NeBot] (w : Tendsto ρ' L (𝓝 ρ)) (z : Tracks L E' E)
    (a : Tracks L A' A) (b : Tracks L B' B) (c : Tracks L C' C) (d : Tracks L D' D)
    (h : ∀ᶠ x in L, Cross (ρ' x) (E' x) (A' x) (B' x) (C' x) (D' x)) :
    Cross ρ E A B C D := by
  have e := (Complex.continuous_re.tendsto _).comp
    (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => z i j)
  exact le_of_tendsto_of_tendsto (e.const_mul 2) (w.mul ((a.pairs b).add (c.pairs d))) h

def times (u : ℝ) (A : Grid m) : Grid m := fun i j => (u:ℂ)*A i j

lemma match_times (A B : Grid m) (u v : ℝ) :
    matchSum (times u A) (times v B) = (u*v)*matchSum A B := by
  unfold matchSum times
  rw [← Complex.re_ofReal_mul,Complex.ofReal_mul]
  simp only [map_mul,Complex.conj_ofReal,Finset.mul_sum]
  refine congrArg Complex.re (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  ring

theorem normalized {u v w : ℝ} (p : 0 < w)
    (h : Cross 1 (times w E) (times u A) (times v B) (times u C) (times v D)) :
    Cross (u*v/w) E A B C D := by
  rw [Cross,match_times,match_times,one_mul] at h
  unfold times at h
  simp only [← Finset.mul_sum,Complex.re_ofReal_mul] at h
  unfold Cross
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [h]

#print axioms Tracks.pairs
#print axioms Cross.limit
#print axioms match_times
#print axioms normalized

end YMCS.Marked.CrossTrace
