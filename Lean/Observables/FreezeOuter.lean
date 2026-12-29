import FreezeSqueeze

/-!
# Sending the separation and the outside padding to infinity at the same time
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

open Five.Exterior.Counts (Ready)
variable {ρ σ : ℝ}

variable {t₁ : ι → ℕ}

def endTable (β : ℝ) (l : ℕ) (d : Axis) (r : ℕ) (L₀ : Fin m → Input → ℂ) (i k : Fin m) :=
  remoteValue β l d r (L₀ k) (L₀ i)

lemma Charted.within (v : Charted d r L₀) (i : Fin m) : With d r (L₀ i) := ⟨v.1 i,v.2 i⟩

lemma end_limit (h : Thermodynamic β l m₀ μ) (v : Charted d r L₀) (z : Fin m → ℂ) :
    Tendsto (fun s => quad (table β l d r L₀ s) z) atTop (𝓝 (quad (endTable β l d r L₀) z)) :=
  quad_limit tendsto_const_nhds fun i k => pair_limit_infinite h (v.within k) (v.within i)

lemma scaled_plateau (h : Thermodynamic β l (m₀+1) μ) (v : Charted 2 r L₀)
    (g : Comparable φ a₀ b₀ n₀) (k : Comparable φ a₀ b₀ t₀) (z : Fin m → ℂ) :
    Tendsto (fun j => scaled β l (a₀ j) (b₀ j) r (n₀ j) L₀ (t₀ j) z) φ
      (𝓝 (((m₀+1:ℕ):ℝ) * quad (endTable β l 2 r L₀) z)) := by
  obtain ⟨q,p,w⟩ := across h k
  have y := (heat_top h k).const_sub 1
  rw [sub_self] at y
  have e := (end_limit h v z).const_mul ((m₀+1:ℕ):ℝ)
  refine converge (F:=fun j s => scaled β l (a₀ j) (b₀ j) r (n₀ j) L₀ s z)
    (comparable_top k) p y e
    (fun s => scaled_limit h g v.1 tendsto_const_nhds r s) ?_
  intro s
  filter_upwards [w] with j b
  intro a
  obtain ⟨_,_,o⟩ := represent h.nn l (a₀ j) (b₀ j) v.2 v.cont
  refine ⟨(o.plateau (n₀ j) s (t₀ j) m₀ z).trans ?_,o.anti (n₀ j) z a⟩
  have m := bare_valid (l:ℤ) (a₀ j) (b₀ j) h.nn
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (pow_le_pow_left₀ (div_nonneg (m.1 _) m.top.le) b _))
    (o.nn ..))

lemma outer (g : Comparable φ a₀ b₀ n₀) (k : Comparable φ a₀ b₀ t₀) (r : ℕ) :
    Comparable φ a₀ b₀ (fun i => ticks r (n₀ i) (t₀ i)) := by
  obtain ⟨K,p,v⟩ := g
  obtain ⟨J,_,w⟩ := k
  let c := 2*(r+1)+1
  refine ⟨K+c+2*(J*K),by omega,fun t => ?_⟩
  filter_upwards [v (t+1),w 0] with i u h
  obtain ⟨j,y,a,b,d,e⟩ := u
  obtain ⟨_,_,u,_,_,z⟩ := h
  have x := z.trans (Nat.mul_le_mul_left J (u.1.trans a.2))
  have f : Set.Icc j (K*j) ⊆ Set.Icc j ((K+c+2*(J*K))*j) :=
    Set.Icc_subset_Icc le_rfl (Nat.mul_le_mul_right j (by omega))
  refine ⟨j,by omega,f a,f b,?_⟩
  have q := Nat.le_mul_of_pos_right c (by omega : 0 < j)
  rw [add_mul,add_mul,mul_assoc 2,mul_assoc J]
  unfold c at *
  unfold ticks
  constructor <;> omega

#print axioms Charted.within
#print axioms end_limit
#print axioms scaled_plateau
#print axioms outer

end YMCS.Marked.Corner.Freeze
