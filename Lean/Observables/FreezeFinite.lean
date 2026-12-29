import FreezeSigned

/-!
# Finite-volume rank and plateau bounds directly in terms of the signed lattice law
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

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

theorem Represents.plateau (h : Represents β l a b r L₀ Y W₁)
    (n s t k₀ : ℕ) (c₀ : Fin m → ℂ) :
    scaled β l a b r n L₀ s c₀ ≤ scaled β l a b r n L₀ t c₀ +
      penalty (bareList l β a b) k₀ s t * scaled β l a b r n L₀ 0 c₀ := by
  have b : Tendsto (fun j => penalty (Cutoff.raw (Y j)) k₀ s t) atTop
      (𝓝 (penalty (bareList l β a b) k₀ s t)) :=
    (tendsto_const_nhds.sub ((h.1 k₀).pow (2*t))).add ((h.1 (k₀+1)).pow s)
  refine le_of_tendsto_of_tendsto (h.limit n s c₀)
    ((h.limit n t c₀).add (b.mul (h.limit n 0 c₀))) (.of_forall fun j => ?_)
  simp only [sequence,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (price_path ..) (pow_nonneg (raw_nn ..) _)

theorem Represents.rank (h : Represents β l a b r L₀ Y W₁) (n s : ℕ) (b₀ : k₀^2 < m) :
    ∃ c₀ : Fin m → ℂ, ‖c₀‖ = 1 ∧
      scaled β l a b r n L₀ s c₀ ≤ unitWeight (bareList l β a b) k₀ ^ s *
        scaled β l a b r n L₀ 0 c₀ := by
  choose Z₁ p v using fun j => suppressed (n+1) s (W₁ j) b₀
  obtain ⟨c,y,u,g,t⟩ := Padding.unit_subsequence p
  refine ⟨c,y,le_of_tendsto_of_tendsto (h.2 u g t n s)
    ((((h.1 k₀).comp g).pow s).mul (h.2 u g t n 0)) (.of_forall fun j => ?_)⟩
  simp only [Function.comp_apply,sequence,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (v _) (pow_nonneg (raw_nn ..) _)

#print axioms Represents.plateau
#print axioms Represents.rank

end YMCS.Marked.Corner.Freeze
