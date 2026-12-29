import SpanNear
/-!
# Choose the pressure from the far cube and work backwards
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

def residual (F : Logs) (p C : ℝ) (s : Shape3) :=
  F s - p * vol s - C

def pressure (F : Logs) (L : ℕ) (C : ℝ) := (F (L,L,L)-C)/(L:ℝ)^3

lemma end_zero (F : Logs) (z : 3 ≤ L) (C : ℝ) :
    residual F (pressure F L C) C (L,L,L) = 0 := by
  have q : 0 < L := by omega
  simp only [residual,pressure,vol,show (L:ℝ)*L*L=(L:ℝ)^3 by ring,div_mul_cancel₀ _ (by positivity : (L:ℝ)^3 ≠ 0)]
  ring

lemma back (h : Aligned F L C ε) (z : 3 ≤ L) (u : Edge L x) (v : Edge L y)
    (a : |residual F p C (L,x,y)| ≤ 601*ε) :
    |residual F p C (1,x,y)| ≤ 601*ε := by
  have e : (L:ℝ)*residual F p C (1,x,y) =
      ((L:ℝ)-1)*(edgeLog F L x y-C)+residual F p C (L,x,y) := by
    simp only [residual,vol]
    linear_combination -(edge_eq F z x y)
  have t : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have pos : (0:ℝ) < L := one_pos.trans_le t
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos,← abs_mul,e,abs_of_pos pos]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr t)]
  linarith only [mul_le_mul_of_nonneg_left (h x y u v) (sub_nonneg.mpr t),a]

lemma cycle (b : CyclicLogs F) (u : 0 < t) (v : 0 < x) (a : 0 < y) :
    residual F p C (t,x,y) = residual F p C (y,t,x) := by
  rw [residual,residual,b _ _ _ u v a]
  simp only [vol]
  ring

structure Close (F : Logs) (p C ε : ℝ) (L : ℕ) : Prop where
  a : |residual F p C (1,1,1)| ≤ 601*ε
  b : |residual F p C (1,1,L)| ≤ 601*ε
  d : |residual F p C (1,L,L)| ≤ 601*ε
  e : |residual F p C (L,L,L)| ≤ 601*ε

theorem corners (h : Aligned F L C ε) (cy : CyclicLogs F) (z : 3 ≤ L) (e : 0 ≤ ε) :
    Close F (pressure F L C) C ε L := by
  have p : 0 < L := by omega
  have a : Edge L 1 := .inl rfl
  have b : Edge L L := .inr rfl
  have d : |residual F (pressure F L C) C (L,L,L)| ≤ 601*ε := by
    rw [end_zero F z C,abs_zero]; positivity
  have h₃ := back h z b b d
  have h₂ := back h z a b (by rw [cycle cy p one_pos p,cycle cy p p one_pos]; exact h₃)
    (p:=pressure F L C)
  have h₁ := back h z a a (by rw [cycle cy p one_pos one_pos,cycle cy one_pos p one_pos]; exact h₂)
    (p:=pressure F L C)
  exact ⟨h₁,h₂,h₃,d⟩

#print axioms back
#print axioms corners

end YMCS.Marked.FiniteLevel.WindowTest
