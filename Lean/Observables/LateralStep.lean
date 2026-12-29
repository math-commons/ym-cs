import PeriodicMinimum

/-!
# Choose the interpolation stride independently of the transfer time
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

lemma side_step (V : Cuts) (p : 2 ≤ t) (f : t ≤ K) (he : 0 ≤ ε) (e : fee r*ε < 1)
    (a : ∀ m, 0 < m → m ≤ r+1 → u (weights (V.D (m*t)) t) (r+1) ≤ ε)
    (b : ∀ x, t ≤ x → x ≤ 2*size r*K → u (weights (V.W x) t) (r+1) ≤ ε)
    (l : t ≤ s) (h : s ≤ 4*size r*K) :
    u (weights (V.W s) t) (r+1) ≤ fee r*ε := by
  have k := le_mul_of_one_le_left he (fee_one r)
  have q := k.trans e.le
  rcases le_or_gt s (2*size r*K) with z|z
  · exact (b s l z).trans k
  have y := a 1 one_pos (by omega)
  rw [one_mul] at y
  have v : t ≤ size r*K := f.trans (Nat.le_mul_of_pos_left _ (size_pos _))
  exact restore V p l he e
    (extend (by omega : 0 < K) (one_pos.trans_le (degree_one r)) he
      (val V t) (nodes V t r) (nodes_ok V p r)
      (fun _ u _ m j => truncate V p m (((Nat.mul_le_mul_right t (size_hi r)).trans (Nat.mul_le_mul_left _ f)).trans u) q (a _ m j))
      (fun _ u w => seed V p (v.trans u) (y.trans q) (b _ (v.trans u) w)) z h)


lemma side_node (f : t ≤ K) (a : 0 < m) (b : m ≤ r+1) :
    m*t ∈ Set.Icc t (2*size r*K) :=
  ⟨(multiple t a b).1,(multiple t a b).2.trans (Nat.mul_le_mul_left _ f)⟩

lemma side_x (v : 0 ≤ β) (p : 2 ≤ t) (f : t ≤ K) (he : 0 ≤ ε) (e : fee r*ε < 1)
    (a : ∀ m ∈ Set.Icc t (2*size r*K), score β k r t y m ≤ ε)
    (b : ∀ m ∈ Set.Icc t (2*size r*K), score β k r t m y ≤ ε)
    (l : t ≤ x) (h : x ≤ 4*size r*K) :
    score β k r t x y ≤ fee r*ε :=
  side_step (acrossX v k y) p f he e (fun _ i j => a _ (side_node f i j))
    (fun _ i j => b _ ⟨i,j⟩) l h

lemma side_y (v : 0 ≤ β) (p : 2 ≤ t) (f : t ≤ K) (he : 0 ≤ ε) (e : fee r*ε < 1)
    (a : ∀ m ∈ Set.Icc t (2*size r*K), score β k r t m x ≤ ε)
    (b : ∀ m ∈ Set.Icc t (2*size r*K), score β k r t x m ≤ ε)
    (l : t ≤ y) (h : y ≤ 4*size r*K) :
    score β k r t x y ≤ fee r*ε :=
  side_step (acrossY v k x) p f he e (fun _ i j => a _ (side_node f i j))
    (fun _ i j => b _ ⟨i,j⟩) l h

#print axioms side_step
#print axioms side_node
#print axioms side_x
#print axioms side_y

end YMCS.Five.Exterior.Counts
