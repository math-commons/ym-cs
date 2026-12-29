import FreezeMoment

/-!
# An exponentially damped direction on any sufficiently long finite list
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Freeze
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type*} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

lemma unit_range (V : Cutoff.Panel) (i : ℕ) :
    unitWeight (Cutoff.raw V) i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (raw_nn ..) (raw_nn ..),?_⟩
  rcases (raw_nn V 0).eq_or_lt with e|e
  · rw [unitWeight,← e,div_zero]
    exact zero_le_one
  exact (div_le_one e).mpr (ordered V (Nat.zero_le i))

lemma ratio_range (V : Cutoff.Panel) (i : ℕ × ℕ) :
    ratio (Cutoff.raw V) i ∈ Set.Icc (0:ℝ) 1 := by
  have a := unit_range V i.1
  have b := unit_range V i.2
  exact ⟨mul_nonneg a.1 b.1,mul_le_one₀ a.2 b.1 b.2⟩

lemma path_anti (V : Cutoff.Panel) (A : WilsonSlice.Mat V.J) (n : ℕ) :
    Antitone (path V A n) := by
  intro s t b
  suffices path V A n t ≤ 1 * path V A n s + 0 * path V A n 0 by simpa using this
  refine path_bound n fun i j _ => ?_
  rw [one_mul,add_zero]
  exact pow_le_pow_of_le_one (ratio_range V _).1 (ratio_range V _).2 b

lemma ratio_upper (V : Cutoff.Panel) {i j r : ℕ}
    (h : Cutoff.raw V i * Cutoff.raw V j ≤ Cutoff.raw V 0 * Cutoff.raw V r) :
    ratio (Cutoff.raw V) (i,j) ≤ unitWeight (Cutoff.raw V) r := by
  simp only [ratio,unitWeight,div_mul_div_comm]
  rcases (raw_nn V 0).eq_or_lt with e|e
  · simp [← e]
  rw [div_le_div_iff₀ (mul_pos e e) e]
  exact (mul_le_mul_of_nonneg_right h e.le).trans_eq (by ring)

theorem suppressed (n s : ℕ) (W : Fin m → WilsonSlice.Mat V.J) (b : r^2 < m) :
    ∃ c₀ : Fin m → ℂ, ‖c₀‖ = 1 ∧
      path V (Padding.combine W c₀) n s ≤
        unitWeight (Cutoff.raw V) r ^ s * path V (Padding.combine W c₀) n 0 := by
  obtain ⟨z,p,k⟩ := escape W b
  refine ⟨z,p,?_⟩
  have h : path V (Padding.combine W z) n s ≤
      0 * path V (Padding.combine W z) n 0 +
      unitWeight (Cutoff.raw V) r ^ s * path V (Padding.combine W z) n 0 := by
    refine path_bound n fun i j e => ?_
    rw [zero_mul,zero_add]
    exact pow_le_pow_left₀ (ratio_range V _).1 (ratio_upper V (price_off k i j e)) _
  simpa using h

#print axioms unit_range
#print axioms ratio_range
#print axioms path_anti
#print axioms ratio_upper
#print axioms suppressed

end YMCS.Marked.Corner.Freeze
