import FusionSignal
/-!
# Separation of eight pair centers and the local activity test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
variable {I : Type} [Fintype I]
variable {l r n : ℕ} {c : Free.Span} {d u v : ℝ}

open LocalPair
variable {α : Type} {U : Filter α} [U.NeBot]
variable {D : α → ℝ} {z : ℂ}
variable {A : α → Lines Unit} {B : α → Lines Vertex}

def PairComparison (U : Filter α) (l : ℕ) (c : Free.Span) (D : α → ℝ)
    (A : α → Lines Unit) (z : ℂ) :=
  Compared U (fun x => (D x:ℂ)^6 * two l c (D x)) A z

def CopyComparison (U : Filter α) (l : ℕ) (c : Free.Span) (D : α → ℝ)
    (B : α → Lines Vertex) (z : ℂ) :=
  Compared U (fun x => (D x:ℂ)^48 * sixteen l c (D x)) B z

def Clusters (U : Filter α) (l : ℕ) (c : Free.Span) (D : α → ℝ) :=
  Tendsto (fun x => (D x:ℂ)^48 * sixteen l c (D x) -
    ((D x:ℂ)^6 * two l c (D x))^8) U (𝓝 0)

omit [U.NeBot] in
lemma PairComparison.value (q : PairComparison U l c D A z) :
    Tendsto (fun x => (D x:ℂ)^6 * two l c (D x)) U (𝓝 (3*z^2)) := by
  simpa only [Fintype.card_unit,pow_one] using Compared.limit q

omit [U.NeBot] in
theorem separate (q : PairComparison U l c D A z) (b : CopyComparison U l c D B z) :
    Clusters U l c D := by
  have n : Fintype.card Vertex = 8 := by simp [Vertex,Axis]
  have v := Compared.limit b
  rw [n] at v
  simpa only [Clusters,sub_self] using v.sub (q.value.pow 8)

theorem cluster_signal {w : ℂ} (a : w ≠ 0) (d : Tendsto D U (𝓝 0))
    (p : ∀ᶠ x in U, 0 < D x)
    (q : Tendsto (fun x => (D x:ℂ)^6 * two l c (D x)) U (𝓝 w))
    (b : Clusters U l c D) : signal l c 2 := by
  have v := b.add (q.pow 8)
  simp only [sub_add_cancel,zero_add] at v
  refine signal_from_limits (norm_pos_iff.mpr a) d p ?_ ?_
  · simpa only [scaled_two] using q.norm
  simpa only [scaled_sixteen,norm_pow] using v.norm

theorem from_pair (a : z ≠ 0) (d : Tendsto D U (𝓝 0))
    (p : ∀ᶠ x in U, 0 < D x) (q : PairComparison U l c D A z)
    (b : Clusters U l c D) : signal l c 2 :=
  cluster_signal (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ a)) d p q.value b

#print axioms PairComparison.value
#print axioms separate
#print axioms cluster_signal
#print axioms from_pair

end YMCS.Marked.FiniteLevel.MixedUV
