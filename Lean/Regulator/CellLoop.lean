import CellLayer
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle

variable {n : ℕ}

def product (A : Fin (n+1) → Mat J) := partialProduct A (Fin.last n)

lemma product_smul (P : Fin (n+1) → Mat J) (c : Fin (n+1) → ℂ) :
    product (fun t => c t • P t) = (∏ t, c t) • product P := by
  have h (t : Fin (n+1)) :
      partialProduct (fun t => c t • P t) t = (∏ a ∈ Finset.Iic t, c a) • partialProduct P t := by
    induction t using Fin.induction with
    | zero =>
      have q : Finset.Iic (0 : Fin (n+1)) = {0} := by
        ext t
        rw [mem_Iic,mem_singleton]
        exact ⟨fun q => le_antisymm q (Fin.zero_le _),fun q => q.le⟩
      simp [partialProduct,q]
    | succ t ih =>
      have q : Finset.Iic t.succ = insert t.succ (Finset.Iic t.castSucc) := by
        ext a; simp [Fin.le_def,Fin.ext_iff]; omega
      have w : t.succ ∉ Finset.Iic t.castSucc := by simp [Fin.le_def]
      rw [first,first,ih,q,prod_insert w,smul_mul_assoc,mul_smul_comm,smul_smul]
  have e : Finset.Iic (Fin.last n) = Finset.univ := by ext; simp [Fin.le_def]; omega
  simpa only [product,e] using h (Fin.last n)

structure Open (X G J : Type) [TopologicalSpace X] [TopologicalSpace G]
    [Group G] [Fintype J] [MeasurableSpace G] (ν : Measure G) where
  M : X → Mat J
  P : X → X → G → Mat J
  m : Continuous M
  p : Continuous (fun a : X × X × G => P a.1 a.2.1 a.2.2)
  positive : ∀ x, (M x).PosSemidef
  reflect : ∀ y x v, (P y x v)ᴴ = P x y v⁻¹
  cut : Cleaves ν P

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {ν : Measure G}

def Open.walk (A : Open X G J ν) (x : Fin (n+1) → X) (v : Fin (n+1) → G) :=
  trace (product (fun t => A.P (x (finRotate _ t)) (x t) (v t) * A.M (x t)))

lemma product_trace {r : ℕ} {F : Mat I → Mat J} (h : Copies r F)
    (P : Fin (n+1) → Mat I) :
    trace (product (fun t => F (P t))) = (↑(‖trace (product P)‖^2) : ℂ)^r := by
  rw [product,h.product,h.read]
  rfl

end Bridge

end
end YMCS.Torus
