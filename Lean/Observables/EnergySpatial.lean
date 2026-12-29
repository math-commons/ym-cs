import EnergyStationary

/-!
# Separating two copies of the same positive-time word
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

open Torus
open ThermalBound (Scalar)
open Space Half
open CommonTime (excited invariant Gap)
variable {m : ℕ} {P Q : Plan m} {w : StateWord} {L d e f g : ℝ}
variable {U : Period → E →L[ℂ] E}

def Apart (P : Plan m) (L : ℝ) := ∀ i j, P.pos j 0 < P.pos i 0 + L

lemma apart (P : Plan m) : ∀ᶠ L in atTop, Apart P L := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [eventually_gt_atTop (P.pos j 0-P.pos i 0)] with L h
  linarith

def copies (P : Plan m) (L u v : ℝ) :=
  Space.joined (move P u) (move P v) (axis 0 L)

lemma copy_upper (p : Upper P) (h : Apart P L) (s t : ℝ≥0) : Upper (copies P L s t) := by
  have a := p.move_upper _ s.2
  have b := p.move_upper _ t.2
  constructor
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    all_goals simp only [copies,Space.joined,Fin.append_left,Fin.append_right]
    · exact fun e => congrArg _ (a.1 (add_right_cancel e))
    · intro e
      have w := congrFun e 0
      simp only [shift,move,clock,axis,show (0:Axis) ≠ 2 by decide,↓reduceIte,add_zero] at w
      exact ((h _ _).ne w.symm).elim
    · intro e
      have w := congrFun e 0
      simp only [shift,move,clock,axis,show (0:Axis) ≠ 2 by decide,↓reduceIte,add_zero] at w
      exact ((h _ _).ne w).elim
    exact fun e => congrArg _ (b.1 e)
  intro j
  induction j using Fin.addCases with
  | left i =>
    simpa only [copies,Space.joined,Fin.append_left,shift,axis,show (2:Axis) ≠ 0 by decide,
      ↓reduceIte,add_zero] using! a.2 i
  | right i =>
    simpa only [copies,Space.joined,Fin.append_right] using! b.2 i

def word (w : StateWord) (L : ℝ) (s t : ℝ≥0) : StateWord :=
  if h : Apart w.data L then ⟨_,_,copy_upper w.upper h s t⟩ else empty

lemma copy_kernel (g : Theory l A φ) (w : StateWord) (h : Apart w.data L)
    (s t u v δ : ℝ≥0) :
    ⟪φ (word w L u v),A.T δ (φ (word w L s t))⟫_ℂ =
      plane l (pair (move (copies w.data L s t) δ) (copies w.data L u v)) := by
  rw [g.shifts.2,g.products.inner,word,dif_pos h,word,dif_pos h]
  change InfiniteBox.sign (pair w.data w.data) *
    plane l (pair (move (copies w.data L s t) δ) (copies w.data L u v)) = _
  rw [sign_double,one_mul]

#print axioms apart
#print axioms copy_upper
#print axioms copy_kernel

end YMCS.Marked.InfiniteBox.Doubling
