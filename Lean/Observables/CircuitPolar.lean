import CircuitSample

/-!
# Polarization preserves the finite list of macroscopic time exponents
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

open Torus Torus.Rigid Torus.Bridge Chart
open WilsonSlice TimeCycle Plane Strip
open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
open Freeze
open Dominance (markMass markMass_nn)
variable {l : ℕ} {Y : ℕ → Cutoff.Panel}
variable {W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}
variable {L : Fin m → Input → ℂ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι}

variable {X : ι → ℕ → ℝ} {A : Fin d → ℝ} {J R : ι → ℕ}
variable {F : ι → ℕ → ℕ → ℝ} {B : ℝ}

open InfiniteBox (quad quad_limit)
variable {U : ι → ℕ → (Fin 2 → ℂ) → ℝ} {P : ι → ℝ}
variable {z : PairIndex d → ℝ}

def Covered (V : Ultrafilter ι) (z : PairIndex d → ℝ) (N : ℕ)
    (U : ι → ℕ → (Fin 2 → ℂ) → ℝ) :=
  ∀ c, ∃ b : PairIndex d → ℝ, ∀ j, j < N →
    Tendsto (fun i => U i j c) (↑V) (𝓝 (∑ k, b k * z k ^ j))

lemma unpack_mul (p x y u v : ℝ) :
    unpack (p*x) (p*y) (p*u) (p*v) = (p:ℂ) * unpack x y u v := by
  unfold unpack
  push_cast
  ring

lemma unpack_four (a b c e : PairIndex d → ℝ) (z : PairIndex d → ℝ) (j : ℕ) :
    unpack (∑ k, a k*z k^j) (∑ k, b k*z k^j) (∑ k, c k*z k^j) (∑ k, e k*z k^j) =
      ∑ k, unpack (a k) (b k) (c k) (e k) * (z k:ℂ)^j := by
  simp only [unpack,← sum_sub_distrib,sum_div,Complex.ofReal_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

def offdiag (U : (Fin 2 → ℂ) → ℝ) :=
  unpack (U ![1,1]) (U ![1,Complex.I]) (U ![1,0]) (U ![0,1])

lemma offdiag_eq (Q : Fin 2 → Fin 2 → ℂ) (p : ℝ) (e : conj (Q 0 1) = Q 1 0) :
    offdiag (fun c => p * quad Q c) = (p:ℂ) * Q 0 1 := by
  unfold offdiag
  rw [unpack_mul,unpack_eq Q e]

lemma offdiag_tends {g : ι → (Fin 2 → ℂ) → ℝ} {x y u v : ℝ}
    (w : Tendsto (fun i => g i ![1,1]) φ (𝓝 x))
    (r : Tendsto (fun i => g i ![1,Complex.I]) φ (𝓝 y))
    (t : Tendsto (fun i => g i ![1,0]) φ (𝓝 u))
    (s : Tendsto (fun i => g i ![0,1]) φ (𝓝 v)) :
    Tendsto (fun i => offdiag (g i)) φ (𝓝 (unpack x y u v)) :=
  unpack_cont.continuousAt.tendsto.comp (w.prodMk_nhds (r.prodMk_nhds (t.prodMk_nhds s)))

theorem Covered.expand (a : Covered V z N U) (p : B ≠ 0)
    (e : ∀ j, j < N → Tendsto (fun i => offdiag (U i j)) (↑V) (𝓝 ((B:ℂ)*f (j+1)))) :
    Expansion univ z N f := by
  obtain ⟨w,x⟩ := a ![1,1]
  obtain ⟨r,y⟩ := a ![1,Complex.I]
  obtain ⟨t,u⟩ := a ![1,0]
  obtain ⟨s,v⟩ := a ![0,1]
  refine ⟨fun k => (B:ℂ)⁻¹ * unpack (w k) (r k) (t k) (s k),fun j b => ?_⟩
  have g := tendsto_nhds_unique (e j b)
    (offdiag_tends (g:=fun i => U i j) (x j b) (y j b) (u j b) (v j b))
  simp only [mul_assoc]
  rw [← mul_sum,← unpack_four,← g,inv_mul_cancel_left₀ (by exact_mod_cast p : (B:ℂ) ≠ 0)]

#print axioms unpack_mul
#print axioms unpack_four
#print axioms offdiag_eq
#print axioms offdiag_tends
#print axioms Covered.expand

end YMCS.Marked.Corner.Circuit
