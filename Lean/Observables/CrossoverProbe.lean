import MarkedGridLine

/-!
# Rotate a uniformly bounded reflected insertion through all transfer cuts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Torus.Bridge.Chart.Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

variable {S : Finset ℝ} {c b : ℝ → ℝ}

variable {I J : Type} {P : ℕ → ℝ} {D₀ : ℕ → ℝ → ℝ}
variable {κ : I → ℝ} {τ : J → ℝ} {Λ : I → ℝ → ℝ} {Γ : J → ℝ → ℝ}

variable {K₁ : Type} {υ : K₁ → ℝ}
variable {P₁ : J → K₁ → ℝ → ℝ} {P₂ : K₁ → I → ℝ → ℝ} {P₃ : I → J → ℝ → ℝ}
variable {R : I → J → K₁ → α → ℝ}

structure Probe (φ : Filter α) (G : α → Mesh 1) (l : ℕ) (L U : α → ℕ)
    (W : α → Torus.Bridge.Chart.Input → ℂ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  small : Small φ W L
  bound : ∀ T X Y, Fits φ L U T → Fits φ L U X → Fits φ L U Y →
    ∀ᶠ i in φ, markAt l G W T X Y i ≤ C

def spin (W : α → Torus.Bridge.Chart.Input → ℂ) (i : α) := rename Cyclic.cyc (W i)

lemma Probe.rotate (a : Probe φ G l L U W C) (T X Y : α → ℕ) :
    markAt l G W T X Y =ᶠ[φ] markAt l G (spin W) Y T X := by
  filter_upwards [a.small] with i b
  obtain ⟨_,y,_⟩ := b
  exact Dominance.paid_turn y ..

lemma Probe.spin (a : Probe φ G l L U W C) : Probe φ G l L U (Crossover.spin W) C := by
  refine ⟨a.nn,?_,?_⟩
  · filter_upwards [a.small] with i b
    obtain ⟨r,y,q⟩ := b
    exact ⟨r,y.turn _,q⟩
  intro T X Y t x y
  filter_upwards [a.bound _ _ _ x y t,a.rotate X Y T] with i q r
  exact r.ge.trans q

theorem Probe.anchor_bound (a : Probe φ G l L U W C)
    (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (x : Fits φ L U X) (y : Fits φ L U Y) :
    ∀ᶠ i in φ, Anchor G l W L X Y i 0 ≤ 2*C := by
  have b := (vanish w p (anchor w) x y).1
  have e := (Real.continuous_exp.tendsto _).comp b.neg
  rw [neg_zero,exp_zero] at e
  filter_upwards [a.bound _ _ _ (anchor w) x y,
    e.eventually_lt_const (by norm_num : (1:ℝ) < 2)] with i h q
  let z := adjust l (G i) (2*L i) (X i) (Y i)
  have u := mul_le_mul_of_nonneg_left h (exp_pos (-z)).le
  rw [markAt,mark_eq,← mul_assoc,← exp_add,show -z + adjust l (G i) (2*L i) (X i) (Y i) = 0
    from neg_add_cancel _,exp_zero,one_mul] at u
  exact u.trans (mul_le_mul_of_nonneg_right q.le a.nn)

#print axioms Probe.rotate
#print axioms Probe.spin
#print axioms Probe.anchor_bound

end YMCS.Five.Exterior.Counts.Crossover
