import StripCutWordPad
/-! A final empty slice acts on the left of the transfer product. The factors already present stay in their original order. -/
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

def finish : (d : ℕ) → Word A B d → Word A B (d+1)
  | 0, u => Fin.cons (α := fun _ => SliceTest A B) (u 0) (fun _ => .empty)
  | d+1, u => Fin.cons (α := fun _ => SliceTest A B) (u 0)
      (finish d (fun i => u i.succ))

lemma finish_chain {P : SliceTest A B → WilsonSlice.Mat H.J} (e : P .empty = H.T)
    (u : Word A B d) : chain P (d+1) (finish d u) = H.T * chain P d u := by
  induction d with
  | zero => simp only [finish,chain,Fin.cons_zero,Fin.cons_succ,e]
  | succ d ih =>
    rw [finish,chain]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [ih,chain,Matrix.mul_assoc]

def appendEmpty (u : Word A B d) : (s : ℕ) → Word A B (d+s)
  | 0 => u
  | s+1 => finish (d+s) (appendEmpty u s)

lemma appendEmpty_chain {P : SliceTest A B → WilsonSlice.Mat H.J} (e : P .empty = H.T)
    (u : Word A B d) (s : ℕ) :
    chain P (d+s) (appendEmpty u s) = H.T^s * chain P d u := by
  induction s with
  | zero => simp [appendEmpty]
  | succ s ih =>
    change chain P (d+s+1) (finish (d+s) (appendEmpty u s)) = _
    rw [finish_chain e,ih,pow_succ' H.T s,Matrix.mul_assoc]

def place (u : Word A B d) (s a : ℕ) : Word A B (d+s) :=
  (show d+min a s+(s-min a s) = d+s by omega) ▸
    prependEmpty (appendEmpty u (min a s)) (s-min a s)

lemma cast_chain {P : SliceTest A B → WilsonSlice.Mat H.J} {l : ℕ}
    (u : Word A B d) (v : d = l) : chain P l (v ▸ u) = chain P d u := by
  subst l
  rfl

lemma place_chain {P : SliceTest A B → WilsonSlice.Mat H.J} (e : P .empty = H.T)
    (u : Word A B d) {s a : ℕ} (v : a ≤ s) :
    chain P (d+s) (place u s a) = H.T^a * chain P d u * H.T^(s-a) := by
  unfold place
  rw [cast_chain,prependEmpty_chain e,appendEmpty_chain e,min_eq_left v]

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
