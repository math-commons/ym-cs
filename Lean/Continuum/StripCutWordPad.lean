import StripCutWordFull
/-! Placing an empty prependEmpty before both words moves twice its length into the outer free arc. This identity is exact before either limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ}

def prependEmpty (u : Word A B d) : (s : ℕ) → Word A B (d+s)
  | 0 => u
  | s+1 => Fin.cons (α := fun _ => SliceTest A B) .empty (prependEmpty u s)

lemma prependEmpty_chain {P : SliceTest A B → WilsonSlice.Mat H.J} (e : P .empty = H.T)
    (u : Word A B d) (s : ℕ) :
    chain P (d+s) (prependEmpty u s) = chain P d u * H.T^s := by
  induction s with
  | zero => simp [prependEmpty]
  | succ s ih =>
    change chain P (d+s+1) (Fin.cons (α := fun _ => SliceTest A B) .empty (prependEmpty u s)) = _
    rw [chain]
    simp only [Fin.cons_zero,Fin.cons_succ,e,ih,pow_succ H.T s,Matrix.mul_assoc]

lemma transfer_pad (H : Panel) (P Q : WilsonSlice.Mat H.J) (s m n : ℕ) :
    cross H (P*H.T^s) (Q*H.T^s) (m+1) (n+1) = cross H P Q (m+2*s+1) (n+1) := by
  rw [cross,cross,conjTranspose_mul,conjTranspose_pow,H.positive.1.eq,
    ← Matrix.mul_assoc _ Q,trace_mul_comm _ (H.T^s)]
  rw [show m+2*s+1 = s+(m+1)+s by omega,pow_add H.T (s+(m+1)) s,pow_add H.T s (m+1)]
  simp only [Matrix.mul_assoc]

lemma approx_pad (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u v : Word A B d) (s m n : ℕ) :
    approxWord β k j (prependEmpty u s) (prependEmpty v s) m n =
      approxWord β k j u v (m+2*s) n := by
  obtain ⟨H,_,P,e,w⟩ := full_words p k A B j
  rw [approxWord,approxWord,← w,← w,prependEmpty_chain e,prependEmpty_chain e,transfer_pad,
    show size (d+s) (m+1) (n+1) = size d (m+2*s+1) (n+1) by unfold size; omega]

theorem exact_pad (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (s m n : ℕ) :
    entryWord β k (prependEmpty u s) (prependEmpty v s) m n = entryWord β k u v (m+2*s) n :=
  tendsto_nhds_unique ((word_limit p k (prependEmpty u s) (prependEmpty v s) m n).congr'
    (.of_forall fun j => approx_pad p k j u v s m n)) (word_limit p k u v _ _)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
