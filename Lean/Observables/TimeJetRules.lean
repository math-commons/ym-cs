import TimeRegular

/-!
# Shifts and linear operations on the physical difference limits
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

lemma Jets.zero (h : Jets A l r B f) : movingLimit A l B f := by
  cases r with
  | zero => exact h
  | succ => exact h.1

lemma Jets.trim (h : Jets A l (r+1) B f) : Jets A l r B f := by
  induction r generalizing B f with
  | zero => exact h.1
  | succ r ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

lemma Jets.replace (h : Jets A l r B f) (a : ∀ i n, B i n = D i n)
    (b : ∀ t, 0 < t → f t = g t) : Jets A l r D g := by
  have e : B = D := funext fun i => funext (a i)
  subst D
  clear a
  induction r generalizing B f g with
  | zero =>
    intro t p N u
    rw [← b t p]
    exact h.zero t p N u
  | succ r ih =>
    have v (t : ℝ) (p : 0 < t) : f =ᶠ[𝓝 t] g :=
      (lt_mem_nhds p).mono fun z c => b z c
    refine ⟨?_,fun t p => (h.2.1 t p).congr_of_eventuallyEq (v t p).symm,?_⟩
    · intro t p N u
      rw [← b t p]
      exact h.zero t p N u
    exact ih h.2.2 (fun t p => congrArg Neg.neg (v t p).deriv_eq)

def ahead (B : ι → ℕ → ℝ) (i : ι) (n : ℕ) := B i (n+1)

lemma next_ticks (a : Fine A l) (b : tracks A l N t) :
    tracks A l (fun i => N i+1) t := by
  have y : Tendsto (fun i => A i * N i) l (𝓝 t) := b
  simpa only [tracks,Nat.cast_succ,mul_add,mul_one,add_zero] using y.add a.2

lemma Jets.ahead (h : Jets A l r B f) (p : Fine A l) :
    Jets A l r (Time.ahead B) f := by
  induction r generalizing B f with
  | zero => exact fun t b N u => h.zero t b _ (next_ticks p u)
  | succ r ih => exact ⟨fun t b N u => h.zero t b _ (next_ticks p u),h.2.1,ih h.2.2⟩

lemma Jets.add (h : Jets A l r B f) (e : Jets A l r D g) :
    Jets A l r (fun i n => B i n + D i n) (fun t => f t + g t) := by
  induction r generalizing B f D g with
  | zero => exact fun t b N u => (h.zero t b N u).add (e.zero t b N u)
  | succ r ih =>
    refine ⟨fun t b N u => (h.zero t b N u).add (e.zero t b N u),
      fun t b => (h.2.1 t b).add (e.2.1 t b),(ih h.2.2 e.2.2).replace ?_ ?_⟩
    · intro i n
      simp only [delta,down]
      ring
    intro t p
    simp only [negD,deriv_fun_add (h.2.1 t p) (e.2.1 t p)]
    ring

#print axioms Jets.zero
#print axioms Jets.trim
#print axioms Jets.replace
#print axioms next_ticks
#print axioms Jets.ahead
#print axioms Jets.add

end YMCS.Marked.Stress.Time
