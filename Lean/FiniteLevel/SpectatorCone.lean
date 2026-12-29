import FiniteLevel
/-!
# Positivity in the spectator direction
Iterated squared forward differences are nonnegative for positive moment
sequences. The property is closed under pointwise limits. No upper bound on
the number or size of the spectator eigenvalues is used.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

def step (b : ℝ) (F : ℕ → ℝ) (i : ℕ) := F (i+1) - b * F i
def second (b : ℝ) (F : ℕ → ℝ) := step b (step b F)
def applyRoots (F : ℕ → ℝ) : List ℝ → ℕ → ℝ
  | [] => F
  | b :: L => second b (applyRoots F L)

def Spectator (F : ℕ → ℝ) := ∀ L : List ℝ, ∀ n, 0 ≤ applyRoots F L n

variable {P : ℕ → ℝ}
lemma Spectator.nn (p : Spectator P) (n : ℕ) : 0 ≤ P n := p [] n

lemma append_root (L : List ℝ) (b : ℝ) (F : ℕ → ℝ) :
    applyRoots F (L ++ [b]) = applyRoots (second b F) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,applyRoots,applyRoots,ih]

lemma Spectator.next (p : Spectator P) (b : ℝ) : Spectator (second b P) := by
  intro L n
  rw [← append_root]
  exact p _ _

theorem spectral {ι : Type} {c z : ι → ℝ} (a : ∀ i, 0 ≤ c i) (u : ∀ i, 0 ≤ z i)
    (m : ∀ n, HasSum (fun i => c i * z i ^ n) (P n)) : Spectator P := by
  have h (L : List ℝ) :
      ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧
        ∀ n, HasSum (fun i => d i * z i ^ n) (applyRoots P L n) := by
    induction L with
    | nil => exact ⟨c,a,m⟩
    | cons b L ih =>
      obtain ⟨d,e,t⟩ := ih
      refine ⟨fun i => d i * (z i - b)^2,fun i => mul_nonneg (e i) (sq_nonneg _),?_⟩
      intro n
      have f (j : ℕ) := (t (j+1)).sub ((t j).mul_left b)
      refine ((f (n+1)).sub ((f n).mul_left b)).congr_fun ?_
      intro i
      ring
  intro L n
  obtain ⟨d,e,t⟩ := h L
  exact (tsum_nonneg (fun i => mul_nonneg (e i) (pow_nonneg (u i) n))).trans_eq (t n).tsum_eq

theorem Spectator.limit {ι : Type} {f : Filter ι} [f.NeBot] {A : ι → ℕ → ℝ}
    (p : ∀ᶠ i in f, Spectator (A i)) (v : ∀ j, Tendsto (fun i => A i j) f (𝓝 (P j))) :
    Spectator P := by
  have h (L : List ℝ) (n : ℕ) :
      Tendsto (fun i => applyRoots (A i) L n) f (𝓝 (applyRoots P L n)) := by
    induction L generalizing n with
    | nil => exact v n
    | cons b L ih =>
      have w (j : ℕ) := (ih (j+1)).sub ((ih j).const_mul b)
      exact (w (n+1)).sub ((w n).const_mul b)
  exact fun L n => ge_of_tendsto (h L n) (p.mono fun _ y => y L n)

theorem spectator_from_moments {Z : ℕ → ℝ} (a : Torus.ShortTrace.Moments Z)
    {m : ℕ} (p : 0 < m) : Spectator (fun n => Z (m+n)) := by
  obtain ⟨A,h,v⟩ := a
  apply Spectator.limit (A:=fun j n => A j (m+n)) _ (fun n => v _ (by omega))
  apply Eventually.of_forall
  intro j
  obtain ⟨w,b⟩ := (h j).padded
  refine spectral (c:=fun i => w i ^ m) (z:=w) (fun i => pow_nonneg (b.1 i) _) b.1 ?_
  intro n
  simp_rw [← pow_add]
  exact b.2.2 _ (by omega)

#print axioms Spectator.next
#print axioms spectral
#print axioms Spectator.limit
#print axioms spectator_from_moments

end FiveBox
end YMCS.Marked.FiniteLevel
