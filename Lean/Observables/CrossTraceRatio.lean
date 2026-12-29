import CrossTraceSigned

/-!
# A normalized three-volume inequality for complex strip probes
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

variable {e : v = r+1+s} {o : t = n+1+r} {q : u = t+1+v}
variable {X Y : Tests a b r m}

open XJ LinkRP XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (count)

def prob (β : ℝ) (l : ℕ) (f g : Probe a b r) :=
  expectation (N:=rect a b r r) β l (fun U =>
    f (early (N:=rect a b r r) (count a b r r) U) *
      conj (g (late (N:=rect a b r r) (count a b r r) U)))

lemma raw_prob (p : 0 ≤ β) (l : ℕ) (f g : Probe a b r) :
    raw β l f g = (mass β l a b r r:ℂ) * prob β l f g := by
  have z : (mass β l a b r r:ℂ) ≠ 0 := by exact_mod_cast (mass_pos p l a b r).ne'
  rw [prob,expectation,(strict_trace _ p _).1,raw]
  change _ = (mass β l a b r r:ℂ) * (_ / (mass β l a b r r:ℂ))
  rw [mul_div_cancel₀ _ z]
  simp only [mul_assoc]

lemma identify (β : ℝ) (l : ℕ) {f g : Probe a b r}
    {U V : Torus.Field (rect a b r r) → ℂ}
    (h : ∀ W, f (early (N:=rect a b r r) (count a b r r) W) = U W)
    (k : ∀ W, g (early (N:=rect a b r r) (count a b r r) W) = V W) :
    prob β l f g = innerRP β l U V := by
  simp only [prob,innerRP,← patch_reflection (count a b r r),h,k]

set_option maxHeartbeats 1200000 in
theorem estimate (p : 0 ≤ β) (l : ℕ)
    (e : v = r+1+s) (o : t = n+1+r) (q : u = t+1+v)
    (x : ∀ i, Continuous (X i)) (y : ∀ i, Continuous (Y i)) :
    comparison e o q X Y (Padding.factor β l a b v t u) (prob β l) (prob β l) (prob β l) := by
  have h := signed p l e o q x y
  unfold comparison at *
  simp_rw [raw_prob p] at h
  exact normalized (u:=mass β l a b v v) (v:=mass β l a b t t) (mass_pos p l a b u) h

#print axioms raw_prob
#print axioms identify
#print axioms estimate

end YMCS.Marked.CrossTrace
