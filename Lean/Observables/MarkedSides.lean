import MarkedTriple

/-!
# The family of admissible side lengths includes arbitrary integer dilations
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

structure Side (φ : Filter α) (L U T : α → ℕ) where
  len : α → ℕ
  rate : ℝ
  fits : Space φ L U len
  ratio : Ratio φ T len rate

lemma ratio_mul (w : Clover.Window φ G L U ρ) (b : Fits φ L U T) (p : 0 < n) :
    Ratio φ T (fun i => n*T i) n := by
  refine ⟨by exact_mod_cast p,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [floor_positive w,b.above] with i f e
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by exact_mod_cast (show T i ≠ 0 by omega) :
    (T i:ℝ) ≠ 0)]

lemma Space.multiple (t : Space φ L U T) (p : 0 < n) : Space φ L U (fun i => n*T i) := by
  refine ⟨t.1.scale p,?_⟩
  have v := t.2.div_const (n:ℝ)
  rw [zero_div] at v
  refine v.congr fun i => ?_
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,mul_assoc]

def Space.baseSide (t : Space φ L U T) (w : Clover.Window φ G L U ρ) :
    Side φ L U T :=
  ⟨T,1,t,by simpa only [one_mul,Nat.cast_one] using ratio_mul w t.1 one_pos⟩

theorem Space.unbounded (t : Space φ L U T) (w : Clover.Window φ G L U ρ) :
    Unbounded (Side.rate (φ:=φ) (L:=L) (U:=U) (T:=T)) := by
  refine ⟨fun i => i.ratio.1,fun n =>
    ⟨fun i => (n+1)*T i,↑(n+1:ℕ),t.multiple (Nat.succ_pos n),?_⟩,?_⟩
  · exact ratio_mul w t.1 (Nat.succ_pos n)
  · exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

#print axioms ratio_mul
#print axioms Space.multiple
#print axioms Space.unbounded

end YMCS.Five.Exterior.Counts.Crossover
