import CloverShellSmoothCentered
/-! The moving centered product is exactly the localRead observable with the original normalization. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
variable {x : Fin n → ℕ} {y : Fin n → Index} {p : Fin n → Label}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

def productsAt (k : ℤ) (q : Mesh 1) (m b : ℕ) (x : Fin n → ℕ) (y : Fin n → Index)
    (p : Fin n → Label) (s : ℕ) :=
  centeredAt (beta 1 q.a) k m b x y p s / (q.a:ℂ)^(3*n)

def spotGrid (q : Mesh 1) (x : Fin n → ℕ) (y : Fin n → Index) : Observation 1 n :=
  ⟨rectangle S A E q,spots (dim (S.len q) (A.len q) (E.len q)) x y,0⟩

theorem spot_read (k : ℤ) (q : Mesh 1) :
    localRead k p (spotGrid S A E q x y) = productsAt k q (A.len q) (E.len q) x y p (S.len q) := by
  rw [← array_local,array_raw,avg_div]
  let N := dim (S.len q) (A.len q) (E.len q)
  have e : centerList k (rectangle S A E q) p (spots N x y) =
      fun j => meanAt (beta 1 q.a) k (A.len q) (E.len q) (p j) (S.len q) := by
    funext j
    exact target_const _ _ _ _ 0
  unfold rawArray
  change expectation (beta 1 q.a) k (shifted (beta 1 q.a) p (spots N x y)
    (centerList k (rectangle S A E q) p (spots N x y))) / (q.a:ℂ)^(3*n) = _
  rw [e]
  rfl

lemma strip_nonneg (q : stripCap β k i m b B) : stripCap β k i m b (max 0 B) := by
  intro p σ a j
  refine (q p σ a j).trans_le ?_
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (sub_le_sub (le_max_right _ _) le_rfl)) _
end Unpaired

end YMCS.Marked.Shell
end
