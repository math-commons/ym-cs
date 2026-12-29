import StripCutWordOSLower
/-! For positive limiting spare time, the original free arc eventually has enough slots to remove two prefixes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}
variable {C₀ : ℕ → Law} {X₀ : ListWords α R L D}
variable {e : ℕ → ℕ} {h' : ℝ} {i : ℕ}

lemma unpad_arc {m : ℕ → ℕ} (p : ∀ i, 0 < α i) (r : 0 < R)
    (w : Width α R d h) (v : Width α R (fun j => d j + e j) h')
    (u : b < t-2*h') (a : Tendsto (fun i => duration α R i (m i)) atTop (𝓝 (t-2*h-b))) :
    (∀ᶠ i in atTop, 2*e i ≤ m i) ∧
    Tendsto (fun i => duration α R i (m i - 2*e i)) atTop (𝓝 (t-2*h'-b)) := by
  unfold Width at w v
  have y := a.sub ((v.sub w).const_mul 2)
  rw [show t-2*h-b - 2*(h'-h) = t-2*h'-b by ring] at y
  have eq (j : ℕ) : duration α R j (m j) -
      2*(duration α R j (d j+e j)-duration α R j (d j)) =
      α j/R * (((m j+1:ℕ):ℝ)-((2*e j:ℕ):ℝ)) := by
    simp only [duration,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring
  have f : ∀ᶠ j in atTop, 2*e j ≤ m j := by
    filter_upwards [y.eventually (lt_mem_nhds (sub_pos.mpr u))] with j q
    rw [eq] at q
    have a := sub_pos.mp (pos_of_mul_pos_right q (div_pos (p _) r).le)
    exact Nat.le_of_lt_succ (by exact_mod_cast a)
  refine ⟨f,y.congr' (f.mono fun j q => ?_)⟩
  rw [eq]
  simp only [duration,Nat.cast_add,Nat.cast_one,Nat.cast_sub q]
  ring

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
