import WilsonMixedKernel
/-!
# Positive vacuum extension jointly over every spatial contour and reflection parity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}

open Time YMCS.Marked
open scoped ComplexOrder
variable (e : EvenBox N) (f : 1 ≤ β) (C : ℕ → Spatial N)
    {A : Type} [Fintype A] (L : A → ℕ) (x : A → ℤ)


def mixW : Option A → Tape ℤ
  | none => []
  | some i => move (x i) (tagged (L i))

def mixZ (β : ℝ) (k : ℕ) (C : ℕ → Spatial N) (L : A → ℕ) : Option A → ℂ
  | none => 1
  | some i => (shapeMean β k (C (L i)).toContour)⁻¹

lemma move_empty (d : ℤ) : move d [] = [] := rfl

lemma mixLeft (u : ℤ) (i : ℕ) :
    pair β k C [] (move u (tagged i)) = shapeMean β k (C i).toContour := by
  change Time.moment β k C (move u (tagged i)) = _
  rw [moment_move,tagged_mean]

lemma mixRight (u : ℤ) (i : ℕ) :
    pair β k C (move u (tagged i)) [] = shapeMean β k (C i).toContour := by
  rw [pair,reverse_move,tagged_reverse,List.append_nil,moment_move,tagged_mean]

include e f in
theorem mixedVacuum {d : ℤ} (m : d = 0 ∨ d = 1)
    (u : ∀ i, 0 ≤ x i ∧ x i+x i < (N 2).val)
    (nz : ∀ i, shapeMean β k (C (L i)).toContour ≠ 0) :
    LinkRP.formPositive (vacuum (fun i j =>
      across β k (C (L i)) (C (L j)) (x i+x j+d))) := by
  have fr : ∀ j, Front N (mixW L x j)
    | none => fun _ h => (List.not_mem_nil h).elim
    | some j => tagged_front _ (u j).1 (u j).2
  have h := rescale (even_odd_form k C e f (mixW L x) fr m) (mixZ β k C L)
  apply Eq.mp (congrArg LinkRP.formPositive ?_) h
  funext i j
  cases i with
  | none =>
    cases j with
    | none =>
      change 1 * conj (1:ℂ) * Time.moment β k C [] = 1
      rw [Time.moment_one _ _ _ e f,map_one,one_mul,mul_one]
    | some j =>
      rw [mixZ,mixZ,mixW,mixW,move_empty,mixRight,map_inv₀,mean_real _ e f,
        one_mul,inv_mul_cancel₀ (nz j),vacuum]
      simp
  | some i =>
    cases j with
    | none =>
      rw [mixZ,mixZ,mixW,mixW,move_move,mixLeft,map_one,mul_one,
        inv_mul_cancel₀ (nz i),vacuum]
      simp
    | some j =>
      rw [mixZ,mixZ,mixW,mixW,move_move,anti,map_inv₀,mean_real _ e f,vacuum,across,
        show x i+d+x j=x i+x j+d by omega,div_eq_mul_inv,_root_.mul_inv_rev]
      ring

#print axioms mixLeft
#print axioms mixRight
#print axioms mixedVacuum
end YMCS.Torus.WilsonLoop.Profile
