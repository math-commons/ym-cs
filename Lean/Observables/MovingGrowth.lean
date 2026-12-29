import MovingSeed

/-!
# One seed controls every later cube uniformly in the positions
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
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}

def Start (l : ℕ) (P : Plan m) (j : ℕ) (C : ℝ) :=
  Valid P ∧ Room P j ∧ Envelope l P j j j C

lemma start_near (l : ℕ) (p : Fin m → Label) (h : Function.Injective ξ)
    (q : Room ⟨p,ξ⟩ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 ξ, Start l ⟨p,y⟩ j C := by
  obtain ⟨C,c,a⟩ := nearby_seed l p h q
  refine ⟨C,c,?_⟩
  filter_upwards [nearby_room p q,nearby_injective h,a] with y e f g
  exact ⟨⟨f,fun i z => (e.2 i z).1⟩,e,g⟩

theorem uniform_growth (s : Scalar l r) :
    ∃ b : ℕ, ∀ᶠ j in atTop, ∀ {m : ℕ} (P : Plan m) {C : ℝ}, 0 ≤ C →
      Start l P j C → ∀ n, 2*j ≤ n → Envelope l P n n n (C*(n:ℝ)^b) := by
  obtain ⟨K,_,h⟩ := affordable s
  obtain ⟨b,q⟩ := pow_unbounded_of_one_lt (loss K ^ 3) (by norm_num : (1:ℝ)<2)
  obtain ⟨a,t⟩ := eventually_atTop.1 h
  refine ⟨b, eventually_atTop.2 ⟨a,?_⟩⟩
  intro j y m P C p W n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z
    let d := if n < 4*j then j else n/2
    have eq : j ≤ d := by unfold d;split <;> omega
    have e := W.2.1.mono eq
    have := e.1
    have v : 2*d ≤ n := by unfold d;split <;> omega
    have u : n ≤ 4*d := by unfold d;split <;> omega
    have H : Envelope l P d d d (C*(d:ℝ)^b) := by
      by_cases a₀ : 2*j ≤ d
      · exact ih d (by omega) a₀
      by_cases a₁ : d = j
      · rw [a₁]
        exact W.2.2.mono (le_mul_of_one_le_right p (one_le_pow₀ (by exact_mod_cast
          (by omega : 1 ≤ j))))
      have g₁ : ¬ n < 4*j := fun x => a₁ (if_pos x)
      have g₂ : d = n/2 := if_neg g₁
      omega
    have q₁ : K^2 ≤ loss K := by unfold Padding.loss; nlinarith
    have i : band n n := ⟨le_rfl,by omega⟩
    exact (next (by positivity) e v u (t d (y.trans eq)) H i i i).mono
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg K) q₁ 3)
        (by positivity)).trans (absorb C p q.le v))

#print axioms start_near
#print axioms uniform_growth

end YMCS.Marked.InfiniteBox
