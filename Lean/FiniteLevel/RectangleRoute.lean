import RectangleCompare
/-!
# An exact finite certificate from a single moment to the nine-tenths purity test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}
variable {M A U B W C Z m : ℕ}

structure Row where
  steps : ℕ
  u : ℕ
  b : ℕ
  w : ℕ
  c : ℕ
  z : ℕ

def checkRow (M A : ℕ) (i : Row) : Bool :=
  let n := i.steps
  decide (0 < n ∧ A < M ∧ i.u < M ∧ i.w < M ∧ i.z < M ∧
    i.w^(n+1) ≤ i.z^n*M) && cost M n A i.u i.b && cost M n i.u i.w i.c

def passes (M : ℕ) : ℕ → List Row → Bool
  | a, [] => decide (a < M ∧ 9*(M+a)^2 ≤ 10*(M^2+a^2))
  | a, i::xs => checkRow M a i && passes M i.z xs

def span : List Row → ℝ
  | [] => 1
  | i::xs => factor i.steps * span xs

lemma check_sound {i : Row} (p : 0 < M) (d : checkRow M A i)
    (h : Trace F) (q : 0 < t) (r : Wins F t 2 (ratio M A)) :
    0 < factor i.steps ∧ Wins F (t * factor i.steps) 2 (ratio M i.z) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp d
  obtain ⟨e,c⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨j,k,f,g,l,y⟩ := of_decide_eq_true e
  obtain ⟨o,s⟩ := factor_bounds j
  exact ⟨one_pos.trans o,stride h q (by norm_num) o s (ratio_valid p k) (ratio_valid p f)
    (ratio_valid p g) r (cost_sound p j k f c) (cost_sound p j f g b)
    (ratio_valid p l) (time_upper p j y)⟩

lemma defect_eq : Slab.defect F t = 1 - moment (fun s => F s (t*2) (t*2)) t 2 := by
  simp only [Slab.defect,loss,miss,moment,mul_comm t (2:ℝ),mul_comm _ (2:ℝ)]

theorem run {xs : List Row} (p : 0 < M) (d : passes M A xs)
    (h : Trace F) (q : 0 < t) (r : Wins F t 2 (ratio M A)) :
    0 < span xs ∧ Slab.defect F (t * span xs) ≤ 1/10 := by
  induction xs generalizing A t with
  | nil =>
    obtain ⟨e,f⟩ := of_decide_eq_true d
    have g : (9:ℝ)*((M:ℝ)+A)^2 ≤ 10*((M:ℝ)^2+(A:ℝ)^2) := by exact_mod_cast f
    rw [span,mul_one,defect_eq]
    have z : 9/10 ≤ powerPair 2 (ratio M A) := by
      rw [square_ratio p e,div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [g]
    exact ⟨one_pos,sub_le_iff_le_add.mpr (by linarith only [z.trans r])⟩
  | cons i xs ih =>
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp d
    obtain ⟨v,w⟩ := check_sound p b h q r
    obtain ⟨y,z⟩ := ih c (mul_pos q v) w
    rw [span,← mul_assoc]
    exact ⟨mul_pos v y,z⟩

#print axioms check_sound
#print axioms defect_eq
#print axioms run
end YMCS.Marked.FiniteLevel.Rectangle
