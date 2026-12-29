import CellLoop
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Strip
open WilsonSlice TimeCycle
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G} {m n : ℕ}
  (W : Open X G J ν)


def chain (x : ℕ → X) (v : ℕ → G) : ℕ → Mat J
  | 0 => W.M (x 0)
  | n+1 => W.M (x (n+1)) * W.P (x (n+1)) (x n) (v n) * chain x v n

lemma eq_chain {x y : ℕ → X} {v w : ℕ → G}
    (h : ∀ i ≤ n, x i = y i) (q : ∀ i < n, v i = w i) :
    chain W x v n = chain W y w n := by
  induction n with
  | zero => simp only [chain,h 0 le_rfl]
  | succ n ih =>
    rw [chain,chain,h _ le_rfl,h n (by omega),q n (by omega),
      ih (fun i p => h i (by omega)) (fun i p => q i (by omega))]

lemma append (x : ℕ → X) (v : ℕ → G) (n m : ℕ) :
    chain W x v (n+1+m) =
    chain W (fun i => x (n+1+i)) (fun i => v (n+1+i)) m *
      W.P (x (n+1)) (x n) (v n) * chain W x v n := by
  induction m with
  | zero => rw [Nat.add_zero,chain,chain]
  | succ m ih =>
    rw [← Nat.add_assoc,chain,ih]
    conv_rhs => rw [chain]
    simp only [Nat.add_assoc,Matrix.mul_assoc]

lemma adjoint (x : ℕ → X) (v : ℕ → G) (n : ℕ) :
    (chain W x v n)ᴴ =
      chain W (fun i => x (n-i)) (fun i => (v (n-1-i))⁻¹) n := by
  induction n with
  | zero => simp only [chain,(W.positive _).isHermitian.eq,Nat.sub_zero]
  | succ n ih =>
    rw [chain,conjTranspose_mul,conjTranspose_mul,(W.positive _).isHermitian.eq,
      W.reflect,ih]
    have a := append W (fun i => x (n+1-i)) (fun i => (v (n+1-1-i))⁻¹) 0 n
    rw [zero_add,add_comm 1 n] at a
    rw [a,chain]
    simp only [Nat.sub_zero,Nat.add_sub_cancel,Matrix.mul_assoc]
    congr 1
    apply eq_chain
    · intro i _
      congr 1
      omega
    intro i _
    congr 2
    omega

end Strip

end Bridge

end
end YMCS.Torus
