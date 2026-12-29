import BoxWordLimit

/-!
# A polynomial bound on every reflected copy of a fixed finite product
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}

lemma next (p : 0 ≤ H) (g : Room P d) (v : 2*d ≤ n) (u : n ≤ 4*d)
    (t : ∀ a b j, d ≤ a → a ≤ 20*d → d ≤ b → b ≤ 20*d →
      2*d ≤ j → j ≤ 20*d → ∀ᶠ w in BoxControl.fine, toll l a b d j w ≤ K^2)
    (h : Envelope l P d d d H) (x : band n a) (y : band n b) (z : band n c) :
    Envelope l P a b c ((K^2)^3 * H) := by
  have := g.1
  unfold BoxControl.band at *
  have y₁ := (h.cycle.grow g.spin_room (by omega : d < a) p
    (t d d a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).cycle
  have y₂ := (y₁.grow g.spin_room.spin_room (by omega : d < b) (by positivity)
    (t d a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).cycle
  rw [spin_three] at y₂
  have y₃ := (y₂.grow g (by omega : d < c) (by positivity)
    (t a b c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  rw [show K^2 * (K^2 * (K^2 * H)) = (K^2)^3 * H by ring] at y₃
  exact y₃

def Growth (l : ℕ) (P : Plan m) :=
  ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ a b c, band n a → band n b → band n c → Envelope l P a b c (C * (n:ℝ)^j)

theorem growth (s : Scalar l r) (w : Valid P) : Growth l P := by
  obtain ⟨K,q,h⟩ := affordable s
  obtain ⟨m,b⟩ := pow_unbounded_of_one_lt (loss K ^ 3) (by norm_num : (1:ℝ)<2)
  obtain ⟨j,t⟩ := eventually_atTop.1 (h.and w.rooms)
  have g := (t j le_rfl).2
  obtain ⟨C,p,W⟩ := seed l w g
  refine ⟨C,m,p,eventually_atTop.2 ⟨2*j,?_⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z a b' c x y u
    let d := if n < 4*j then j else n/2
    have eq : j ≤ d := by unfold d;split <;> omega
    obtain ⟨f,e⟩ := t d eq
    have := e.1
    have v : 2*d ≤ n := by unfold d;split <;> omega
    have r : n ≤ 4*d := by unfold d;split <;> omega
    have L : Envelope l P d d d (C*(d:ℝ)^m) := by
      by_cases a₀ : 2*j ≤ d
      · exact ih d (by omega) a₀ d d d ⟨le_rfl,by omega⟩ ⟨le_rfl,by omega⟩ ⟨le_rfl,by omega⟩
      by_cases a₁ : d = j
      · rw [a₁]
        exact W.mono (le_mul_of_one_le_right p (one_le_pow₀ (by exact_mod_cast
          (by omega : 1 ≤ j))))
      have g₁ : ¬ n < 4*j := fun x => a₁ (if_pos x)
      have g₂ : d = n/2 := if_neg g₁
      omega
    have q₁ : K^2 ≤ loss K := by unfold Padding.loss; nlinarith
    exact (next (by positivity) e v r f L x y u).mono
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg K) q₁ 3)
        (by positivity)).trans (absorb C p b.le v))

#print axioms next
#print axioms growth

end YMCS.Marked.InfiniteBox
