import SlabPadTrace

/-!
# Polynomial growth by iteration on the shortest side
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}
open BoxControl Shell.Unpaired
open Chart (dim)
variable {c d : ℕ} {w : Mesh 1} {f e : Axis}
open Five.Exterior.LimitRank (Accuracy Fast pref CloseAt)
open Real
variable {P : Period → ℝ} {μ ρ : ℝ}
open Five.Exterior
open ThermalBound (Scalar)

def Seed (l : ℕ) := ∀ n : ℕ, 4 ≤ n → ∃ C : ℝ, 0 ≤ C ∧ Bounded l n n n C

def Polynomial (l : ℕ) :=
  ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ a b c, band n a → band n b → band n c → Bounded l a b c (C * (n:ℝ)^m)

lemma next_bound (p : 0 ≤ H) (q : 1 ≤ K) (g : 4 ≤ d)
    (v : 2*d ≤ n) (u : n ≤ 4*d)
    (t : ∀ a b j, d ≤ a → a ≤ 20*d → d ≤ b → b ≤ 20*d →
      2*d ≤ j → j ≤ 20*d → ∀ᶠ w in BoxControl.fine, toll l a b d j w ≤ K^2)
    (h : Bounded l d d d H) (x : band n a) (y : band n b) (z : band n c) :
    Bounded l a b c (loss K^3 * H) := by
  unfold BoxControl.band at *
  apply triple p q g (by omega) (by omega) (by omega) h <;> apply t <;> omega

lemma absorb (C : ℝ) (p : 0 ≤ C) (h : loss K ^ 3 ≤ 2^m)
    (v : 2*d ≤ n) : loss K ^ 3 * (C * (d:ℝ)^m) ≤ C * (n:ℝ)^m := by
  have y : 2*(d:ℝ) ≤ n := by exact_mod_cast v
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ (d:ℝ)^m)).trans (by rw [← mul_pow];exact pow_le_pow_left₀ (by positivity) y _)) p

theorem iterate (s : Seed l) (q : 1 ≤ K) (h : Affordable l K) : Polynomial l := by
  obtain ⟨m,b⟩ := pow_unbounded_of_one_lt (loss K ^ 3) (by norm_num : (1:ℝ)<2)
  obtain ⟨j,t⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 4))
  have g := (t j le_rfl).2
  obtain ⟨C,p,W⟩ := s j g
  refine ⟨C,m,p,eventually_atTop.2 ⟨2*j,?_⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z a b' c x y u
    let d := if n < 4*j then j else n/2
    have eq : j ≤ d := by unfold d;split <;> omega
    obtain ⟨f,e⟩ := t d eq
    have v : 2*d ≤ n := by unfold d;split <;> omega
    have r : n ≤ 4*d := by unfold d;split <;> omega
    have L : Bounded l d d d (C*(d:ℝ)^m) := by
      by_cases a₀ : 2*j ≤ d
      · exact ih d (by omega) a₀ d d d ⟨le_rfl,by omega⟩ ⟨le_rfl,by omega⟩ ⟨le_rfl,by omega⟩
      by_cases a₁ : d = j
      · rw [a₁]
        exact W.mono p (le_mul_of_one_le_right p (one_le_pow₀ (by exact_mod_cast
          (by omega : 1 ≤ j))))
      have g₁ : ¬ n < 4*j := fun x => a₁ (if_pos x)
      have g₂ : d = n/2 := if_neg g₁
      omega
    have u₀ := loss_pos q
    exact (next_bound (by positivity) q e v r f L x y u).mono
      (by positivity) (absorb C p b.le v)

#print axioms next_bound
#print axioms absorb
#print axioms iterate

end YMCS.Marked.Padding
