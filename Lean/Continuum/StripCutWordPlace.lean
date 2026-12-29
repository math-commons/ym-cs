import StripCutWordSuffix
/-! Each word can split the available padding independently. The two trailing lengths add to the free inner distance. -/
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

lemma cross_place (H : Panel) (P Q : WilsonSlice.Mat H.J) (a c s m n : ℕ) :
    cross H (H.T^a*P*H.T^(s-a)) (H.T^c*Q*H.T^(s-c)) (m+1) (n+1) =
    cross H P Q (m+(s-a)+(s-c)+1) (n+a+c+1) := by
  rw [cross,cross,conjTranspose_mul,conjTranspose_mul,conjTranspose_pow,conjTranspose_pow,
    H.positive.1.eq,← Matrix.mul_assoc _ _ (H.T^(s-c)),trace_mul_comm _ (H.T^(s-c))]
  rw [show m+(s-a)+(s-c)+1 = (s-c)+(m+1)+(s-a) by omega,
    show n+a+c+1 = a+(n+1)+c by omega,
    pow_add H.T ((s-c)+(m+1)) (s-a),pow_add H.T (s-c) (m+1),
    pow_add H.T (a+(n+1)) c,pow_add H.T a (n+1)]
  simp only [Matrix.mul_assoc]

lemma approximate_place (p : 0 ≤ β) (k : ℤ) (j : ℕ) (u v : Word A B d)
    {a c s : ℕ} (l : a ≤ s) (r : c ≤ s) (m n : ℕ) :
    approxWord β k j (place u s a) (place v s c) m n =
      approxWord β k j u v (m+(s-a)+(s-c)) (n+a+c) := by
  obtain ⟨H,_,P,e,w⟩ := full_words p k A B j
  rw [approxWord,approxWord,← w,← w,place_chain e u l,place_chain e v r,cross_place,
    show size (d+s) (m+1) (n+1) = size d (m+(s-a)+(s-c)+1) (n+a+c+1) by
      unfold size; omega]

theorem exact_place (p : 0 ≤ β) (k : ℤ) (u v : Word A B d)
    {a c s : ℕ} (l : a ≤ s) (r : c ≤ s) (m n : ℕ) :
    entryWord β k (place u s a) (place v s c) m n =
      entryWord β k u v (m+(s-a)+(s-c)) (n+a+c) :=
  tendsto_nhds_unique ((word_limit p k (place u s a) (place v s c) m n).congr'
    (.of_forall fun j => approximate_place p k j u v l r m n)) (word_limit p k u v _ _)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
