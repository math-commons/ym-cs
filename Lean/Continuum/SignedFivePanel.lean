import SignedFiveSlopeCell
import SignedFiveWordModulus
/-! Equal steps from exact reciprocal spacing to the measured inverse coupling, in either direction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

variable {g₁ : ℝ → ℂ}

def hop (q : Mesh 1) (m : ℕ) := (beta 1 q.a - hubBeta q) / (m:ℝ)

def checkpoint (q : Mesh 1) (m i : ℕ) := hubBeta q + i * hop q m

lemma hop_le (q : Mesh 1) (m : ℕ) : |hop q m| ≤ 2 / (m:ℝ) := by
  obtain ⟨v₁,t₀⟩ := cell_in q
  unfold leftEnd at v₁
  unfold rightEnd at t₀
  rw [hop,abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold hubBeta
  rw [abs_le]
  constructor <;> linarith

lemma checkpoint_start (q : Mesh 1) (m : ℕ) : checkpoint q m 0 = hubBeta q := by simp [checkpoint]

lemma checkpoint_end (q : Mesh 1) (a : 0 < m) : checkpoint q m m = beta 1 q.a := by
  have y : (m:ℝ) ≠ 0 := by positivity
  rw [checkpoint,hop,mul_div_cancel₀ _ y]
  ring

lemma checkpoint_move (q : Mesh 1) (m i : ℕ) :
    checkpoint q m (i+1) - checkpoint q m i = hop q m := by
  simp only [checkpoint,Nat.cast_add,Nat.cast_one]
  ring

lemma checkpoint_in (q : Mesh 1) (a : 0 < m) {i : ℕ} (e : i ≤ m) :
    checkpoint q m i ∈ betaCell q := by
  have y : (m:ℝ) ≠ 0 := by positivity
  have v₁ : (i:ℝ) ≤ m := by exact_mod_cast e
  have u₁ : |i * hop q m| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul v₁ (hop_le q m) (abs_nonneg _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ y)
  rw [abs_le] at u₁
  unfold checkpoint hubBeta betaCell leftEnd rightEnd
  exact ⟨by linarith,by linarith⟩

def finiteResponse (q : Mesh 1) (m : ℕ) (g₁ : ℝ → ℂ) :=
  ∑ i ∈ range m, (hop q m:ℂ) * g₁ (checkpoint q m i)

end YMCS.Marked.Shell.LocalPhase
end
