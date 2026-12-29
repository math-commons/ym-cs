import CylinderWrap

/-!
# Iterate the time midpoint inequality on an arbitrary fixed base
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma midpoint_bound (l : ℕ) (g : Within S P b₀) (a : 0 ≤ t₀) (v : b₀+2*t₀ ≤ R₀) :
    2 * diagonal S l P R₀ t₀ ≤ diagonal S l P R₀ 0 + diagonal S l P R₀ (2*t₀) := by
  have p := g.later (u:=0) (by norm_num) (by linarith : b₀+0 ≤ R₀)
  have q := g.later (by positivity) v
  let W := ![move P 0,move P (2*t₀)]
  have d : ∀ i, Within S (W i) R₀ := by
    intro i;fin_cases i
    · exact p
    exact q
  have k := (Complex.nonneg_iff.mp (fixed_form (s₀:=fun _ : Fin 2 => m) l p.1 W d ![1,-1])).1
  have u := translation l (p.clear q) (clock t₀)
  rw [balance,zero_add,show 2*t₀-t₀=t₀ by ring] at u
  have w := translation l (q.clear p) (clock (-t₀))
  rw [balance,show 2*t₀ + -t₀=t₀ by ring,zero_sub,neg_neg] at w
  have e (t : ℝ) : sign (move P t) = sign P := rfl
  simp [W,Fin.sum_univ_two,e,u,w] at k
  simp only [diagonal,Complex.mul_re]
  linarith

lemma dyadic_bound (l : ℕ) (g : Within S P b₀) (a : 0 ≤ t₀)
    (n : ℕ) (v : b₀+2^n*t₀ ≤ R₀) :
    diagonal S l P R₀ t₀ ≤ diagonal S l P R₀ 0 +
      (diagonal S l P R₀ (2^n*t₀) - diagonal S l P R₀ 0) / 2^n := by
  induction n generalizing t₀ with
  | zero => simp
  | succ n ih =>
    have i : 2^(n+1)*t₀ = 2^n*(2*t₀) := by ring
    rw [i] at v ⊢
    have y : 2*t₀ ≤ 2^n*(2*t₀) := le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))
    have z := midpoint_bound l g a (by linarith : b₀+2*t₀ ≤ R₀)
    have t := ih (by positivity) v
    rw [pow_succ,← div_div]
    linarith

#print axioms midpoint_bound
#print axioms dyadic_bound

end YMCS.Marked.InfiniteBox.Cylinder
