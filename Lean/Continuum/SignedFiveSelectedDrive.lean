import SignedFiveTreeBudget
import SignedFiveTreeError
/-! A slope evaluated with separately normalized accepted laws at the sampled coupling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

def chosenSlope (k : ℤ) (R : Selection) (q : Mesh 1) (x : Site q.sides) (p : Label) :=
  6 * ∑ y, siteDrive (filteredLaw (beta 1 q.a) k (R q)) y (baseY x p)

def chosenDiff (k : ℤ) (R R₁ : Selection) (q : Mesh 1) :=
  chosenSlope k R q 0 (diag 0) - chosenSlope k R₁ (refGrid q) 0 (diag 0)

def chosenPoly (k : ℤ) (R : Selection) (q : Mesh 1) (x : Fin n → Site q.sides) (p : Fin n → Label) :=
  sumSlope (filteredLaw (beta 1 q.a) k (R q)) x p univ.toList (fun _ => 1)

lemma Reliable.slope (a : Reliable k R) (v : L ∈ sizes) (j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ x p,
      ‖chosenSlope k R q x p - meanDrive k x p (beta 1 q.a)‖ ≤ 1 / scaleCount q ^ j := by
  obtain ⟨V,_,e⟩ := pays_eventually L
  obtain ⟨C,_,y⟩ := a.accurate v (show 0 < 2 by decide)
  filter_upwards [e,wide_eventually v,y (j+3),step_power L (6*V* |markCharge C|) 3 j]
    with q d₀ w h₀ r₀ x p
  rw [chosenSlope,← site_drive k w (cell_pos (cell_in _))]
  exact le_trans (sum_sites d₀ (fun z => (h₀.site (base_word w x p) le_rfl z).close)
    (pow_nonneg q.pos.le _)) r₀

lemma Reliable.poly (a : Reliable k R) (v : L ∈ sizes) (n j : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ (x : Fin n → Site q.sides) (p : Fin n → Label),
      ‖chosenPoly k R q x p - polyDrive k x p univ (fun _ => 1) (beta 1 q.a)‖ ≤
        1 / scaleCount q ^ j := by
  obtain ⟨V,_,e⟩ := pays_eventually L
  obtain ⟨C,_,y⟩ := a.accurate v (Nat.succ_pos n)
  filter_upwards [e,wide_eventually v,y (j+3),step_power L (6*V* |slopeCharge C n|) 3 j]
    with q d₀ w h₀ r₀ x p
  rw [chosenPoly,← tree_drive k w (cell_pos (cell_in _)),sumSlope,sumSlope]
  have g₀ (z : Site q.sides) := (h₀.tree (x:=x) (p:=p) (l:=univ.toList) w
    (word_empty _) (by simp) z).2.close
  simp only [Finset.length_toList,card_univ,Fintype.card_fin] at g₀
  exact le_trans (sum_sites d₀ g₀ (pow_nonneg q.pos.le _)) r₀

end YMCS.Marked.Shell.LocalPhase
end
