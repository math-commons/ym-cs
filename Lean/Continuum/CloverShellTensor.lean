import CloverShellSweep
/-! A single centered signed density represents every label choice at a fixed number of marks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}

def marginals (c : Fin n → Site N) (β : ℝ) (k : ℤ) (i : Fin n) := singleLaw β k (c i)
def central (c : Fin n → Site N) (β : ℝ) (k : ℤ) :=
  sweep (marginals c β k) (tileLaw c β k) univ.toList

def tensor (p : Fin n → Label) := test (fun i => probe (p i))

lemma central_cont (c : Fin n → Site N) (β : ℝ) (k : ℤ) : Continuous (central c β k) :=
  sweep_cont (fun _ => law_cont _ _ _) (law_cont _ _ _) _

lemma tensor_cont (p : Fin n → Label) : Continuous (tensor p) :=
  test_cont fun i => probe_cont (p i)

lemma tensor_le (p : Fin n → Label) (W : Tiles n) : ‖tensor p W‖ ≤ 1 := by
  rw [tensor,test,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => probe_le _ _)

def packet (p : Fin n → Label) (D : Tiles n → ℂ) := ∫ W, D W * tensor p W ∂white n

theorem central_pair (c : Fin n → Site N) (β : ℝ) (k : ℤ) (p : Fin n → Label) :
    packet p (central c β k) =
      ∫ W, tileLaw c β k W *
        ∏ i, (feature i (p i) W - coordinate (p i) (singleLaw β k (c i))) ∂white n := by
  have q := sweep_test (μ:=marginals c β k) (fun _ => law_cont _ _ _) (law_cont c β k)
    (G:=fun i => probe (p i)) (fun i => probe_cont (p i)) (nodup_toList univ)
  simpa only [packet,central,tensor,test,centeredTest,mem_toList,mem_univ,if_true,feature_eq,
    moment,marginals,coordinate] using q

end YMCS.Marked.Shell
end
