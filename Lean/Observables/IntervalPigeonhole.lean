import IntervalConvergence

/-!
# A common rotation of the time circle leaves a definite interval empty
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ}

variable {n : ℕ} {X Y : Samples n} {ρ b : ℝ}
variable {P : Fin n → Label} {S : Finset (Fin n)} {x y : Marks w n}
variable {A : ℝ → ℕ+} {L : Period}

variable {o : α → Mesh 1} {u v : ℝ}


def pitch (N : ℕ) : ℝ := 1 / ((N:ℝ)+1)

lemma pitch_pos (N : ℕ) : 0 < pitch N := by unfold pitch; positivity

lemma pitch_full (N : ℕ) : ((N:ℝ)+1) * pitch N = 1 := by
  unfold pitch
  field_simp

lemma single_hit {N : ℕ} (x : ℝ) (i j : Fin (N+1)) (g : i < j)
    (a : 1-pitch N ≤ Int.fract (x + i.val * pitch N))
    (d : 1-pitch N ≤ Int.fract (x + j.val * pitch N)) : False := by
  have h := pitch_pos N
  have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast g
  have r : (j.val:ℝ)+1 ≤ (i.val:ℝ)+((N:ℝ)+1) := by
    exact_mod_cast (by omega : j.val + 1 ≤ i.val + (N+1))
  have z := mul_le_mul_of_nonneg_right l h.le
  have q := mul_le_mul_of_nonneg_right r h.le
  have t := pitch_full N
  let u := x + i.val * pitch N
  let v := x + j.val * pitch N
  change _ ≤ Int.fract u at a
  change _ ≤ Int.fract v at d
  have y : (⌊u⌋:ℝ) < ⌊v⌋ := by
    have w : u + pitch N ≤ v := by unfold u v; linarith only [z]
    have m := Int.fract_lt_one v
    unfold Int.fract at a m
    linarith only [a,m,w]
  have b : (⌊u⌋:ℝ)+1 ≤ ⌊v⌋ := by
    have i : ⌊u⌋ + 1 ≤ ⌊v⌋ := Int.add_one_le_of_lt (by exact_mod_cast y)
    exact_mod_cast i
  have w : v + pitch N ≤ u + 1 := by unfold u v; linarith only [q,t]
  have m := Int.fract_lt_one u
  unfold Int.fract at d m
  linarith only [d,m,w,b]

theorem vacant_interval {N : ℕ} (l : n ≤ N) (x : Fin n → ℝ) :
    ∃ d : ℝ, ∀ i, Int.fract (x i + d) < 1-pitch N := by
  by_contra! h
  choose f e using fun j : Fin (N+1) => h (j.val * pitch N)
  have b : Function.Injective f := by
    intro i j z
    have r := e i
    rw [z] at r
    rcases lt_trichotomy i j with p|p|p
    · exact (single_hit _ i j p r (e j)).elim
    · exact p
    exact (single_hit _ j i p (e j) r).elim
  have w := Fintype.card_le_of_injective f b
  simp only [Fintype.card_fin] at w
  omega

#print axioms pitch_pos
#print axioms pitch_full
#print axioms single_hit
#print axioms vacant_interval

end YMCS.Marked.XJ.Match.GapContinuation
