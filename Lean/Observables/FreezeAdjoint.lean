import FreezeFinite

/-!
# The signed two-insertion table is Hermitian at every pair of empty lengths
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

lemma raw_symm (p : 0 ≤ β) (l j a b n s : ℕ) (z : ∀ i, Local r 2 (L₀ i))
    (u : ∀ i, Continuous (L₀ i)) (i k : Fin m) :
    conj (rawAt β l j a b r n L₀ s i k) = rawAt β l j a b r n L₀ s k i := by
  obtain ⟨V,_,W,e⟩ := common p l j a b z u
  rw [← e,← e,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_pow,conjTranspose_pow,
    V.positive.isHermitian.eq]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma pair_limit (p : 0 ≤ β) (l a b n s r : ℕ)
    (u : ∀ i, Continuous (L₀ i)) (i k : Fin m) :
    Tendsto (fun j => rawAt β l j a b r n L₀ s i k) atTop
      (𝓝 (((Z (dim (ticks r n s) a b) β l).re:ℂ) * pairAt β l a b r n L₀ s i k)) := by
  unfold pairAt atBox
  rw [← marked_eq p]
  exact marked_limit p _ _ (face_cont (u k) (u i) 2 r s)

theorem pair_symm (p : 0 ≤ β) (l a b n s : ℕ) (z : ∀ i, Local r 2 (L₀ i))
    (u : ∀ i, Continuous (L₀ i)) (i k : Fin m) :
    conj (pairAt β l a b r n L₀ s i k) = pairAt β l a b r n L₀ s k i := by
  have t := Complex.continuous_conj.continuousAt.tendsto.comp (pair_limit p l a b n s r u i k)
  have e := tendsto_nhds_unique (t.congr fun j => raw_symm p l j a b n s z u i k)
    (pair_limit p l a b n s r u k i)
  rw [map_mul,Complex.conj_ofReal] at e
  exact mul_left_cancel₀ (by exact_mod_cast (strict_trace _ p l).2.ne') e

#print axioms raw_symm
#print axioms pair_limit
#print axioms pair_symm

end YMCS.Marked.Corner.Freeze
