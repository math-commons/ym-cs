import WModeChoose
/-! Pass from the Schur estimate with space-time weights to a single pair of dates. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {S m : ℕ} {δ A B : ℝ} {X : Type} [Fintype X] {p : X → ℝ}

def avg2 (p : X → ℝ) (Q : X → X → ℝ) :=
  ∑ x, ∑ y, p x * p y * Q x y

def joint (p : X → ℝ) (m : ℕ) (x : Fin m × X) := p x.2 / m

def row (Q : Fin m × X → Fin m × X → ℝ) (i j : Fin m) (x y : X) := Q (i,x) (j,y)

lemma avg2_const (r : ∑ x, p x = 1) (u : ℝ) : avg2 p (fun _ _ => u) = u := by
  simp only [avg2,← sum_mul,← mul_sum,r,mul_one,one_mul]

lemma avg2_le (a : ∀ x, 0 ≤ p x) {Q V : X → X → ℝ}
    (h : ∀ x y, p x ≠ 0 → p y ≠ 0 → Q x y ≤ V x y) :
    avg2 p Q ≤ avg2 p V := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases u : p x = 0
  · simp [u]
  by_cases v : p y = 0
  · simp [v]
  exact mul_le_mul_of_nonneg_left (h x y u v) (mul_nonneg (a _) (a _))

lemma times (p : X → ℝ) (Q : Fin m × X → Fin m × X → ℝ) :
    avg2 (joint p m) Q = (∑ i, ∑ j, avg2 p (row Q i j)) / (m:ℝ)^2 := by
  simp only [avg2,joint,row,Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem select_dates (s : 0 < S) (d : 0 < δ) (v : 1 ≤ δ^2*S)
    (b : 0 ≤ B) (small : 128*B < A)
    (a : ∀ x, 0 ≤ p x) (r : ∑ x, p x = 1)
    (Q : Fin (length S δ) × X → Fin (length S δ) × X → ℝ)
    (total : A ≤ avg2 (joint p (length S δ)) Q)
    (log : ∀ i j, (delay i j:ℝ) < δ^2*S → ∀ x y, p x ≠ 0 → p y ≠ 0 →
      Q (i,x) (j,y) ≤ B * (1 + Real.log (zoom S (delay i j)))) :
    ∃ i j, δ^2*S ≤ (delay i j:ℝ) ∧ A/2 ≤ avg2 p (row Q i j) := by
  have h := length_pos S δ
  rw [times,le_div_iff₀ (by positivity)] at total
  refine choose_pair s d v b small (fun i j => avg2 p (row Q i j)) total ?_
  intro i j e
  exact (avg2_le a (V:=fun _ _ => _) (log i j e)).trans_eq (avg2_const r _)

#print axioms select_dates

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
