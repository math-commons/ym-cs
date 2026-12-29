import FreezeGap

/-!
# The full complex bilocal estimate at the same decay rate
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

variable {ξ : ℂ} {ι : Type} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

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

variable {n₀ s₀ : ι → ℕ} {Z₀ : ι → Fin m → ℂ}

variable {Q : ℕ → Fin 2 → Fin 2 → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace
variable {A₀ : ℕ → Fin m → Fin m → ℂ}

lemma delta_gram (A B : Fin m → Fin m → ℂ) (c : Fin m → ℂ) :
    quad (A - B) c = quad A c - quad B c := by
  simp only [quad,Pi.sub_apply,mul_sub,sum_sub_distrib,Complex.sub_re]

lemma positive_of (A : Fin m → Fin m → ℂ) (p : ∀ i j, conj (A i j) = A j i)
    (q : ∀ z, 0 ≤ quad A z) : LinkRP.formPositive A := by
  have y : Forms (fun _ => A) := ⟨fun _ => p,fun _ => q,fun _ _ _ _ => le_rfl⟩
  exact y.positive 0

lemma gram_bound (A B : Fin m → Fin m → ℂ)
    (p : ∀ i j, conj (A i j) = A j i) (q : ∀ i j, conj (B i j) = B j i)
    (v : ∀ c, quad B c ≤ quad A c) (i j : Fin m) :
    ‖A i j - B i j‖^2 ≤ ((A j j).re - (B j j).re) * ((A i i).re - (B i i).re) := by
  have x := positive_of (A - B) (fun i j => by simp [p,q])
    (fun c => by rw [delta_gram];exact sub_nonneg.mpr (v c))
  obtain ⟨u,e⟩ := realize x
  change ‖(A - B) i j‖^2 ≤ ((A - B) j j).re * ((A - B) i i).re
  rw [← e,← e,← e,self_real,self_real,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

lemma Band.later (b : Band β l k₀ q) (a : q ∈ Set.Ico (0:ℝ) 1)
    (h : Thermodynamic β l m₀ μ) (v : With d r f) (w : With d r g) (p : s ≤ t) :
    ‖pair β l d r s f g - pair β l d r t f g‖^2 ≤
      (q^s * square β l d r f 0) * (q^s * square β l d r g 0) := by
  have u := forms h (two v w)
  refine (gram_bound _ _ (u.symm s) (u.symm t) (fun c => u.dec c p) 0 1).trans ?_
  exact mul_le_mul (b.variation a h v s t) (b.variation a h w s t) (sub_nonneg.mpr (anti h w p))
    (mul_nonneg (pow_nonneg a.1 _) (nn h v _))

def remoteValue (β : ℝ) (l : ℕ) (d : Axis) (r : ℕ) (f g : Input → ℂ) :=
  limUnder atTop (fun s => pair β l d r s f g)

lemma pair_limit_infinite (h : Thermodynamic β l m₀ μ) (v : With d r f) (w : With d r g) :
    Tendsto (fun s => pair β l d r s f g) atTop (𝓝 (remoteValue β l d r f g)) := by
  obtain ⟨_,p⟩ := face_limit h v w
  rw [remoteValue]
  exact p.limUnder_eq.symm ▸ p

theorem Band.mixed (b : Band β l k₀ q) (a : q ∈ Set.Ico (0:ℝ) 1)
    (h : Thermodynamic β l m₀ μ) (v : With d r f) (w : With d r g) (s : ℕ) :
    ‖pair β l d r s f g - remoteValue β l d r f g‖^2 ≤
      (q^s * square β l d r f 0) * (q^s * square β l d r g 0) := by
  refine le_of_tendsto (((pair_limit_infinite h v w).const_sub _).norm.pow 2) ?_
  exact (eventually_ge_atTop s).mono fun t p => b.later a h v w p

#print axioms delta_gram
#print axioms positive_of
#print axioms gram_bound
#print axioms Band.later
#print axioms pair_limit_infinite
#print axioms Band.mixed

end YMCS.Marked.Corner.Freeze
