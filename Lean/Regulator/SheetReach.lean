import SheetSpacing
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

def Reach (l : ℕ+) (B : ℝ) (m : ℕ) (F : ℝ) (n : ℕ) :=
  B ≤ F ∧ F < B*l.val ∧ m ≤ n

lemma Reach.of_small (hl : 2 ≤ l.val) (p : 0 < s) (q : 0 < B)
    (b : s ≤ (B*l.val^m)⁻¹) :
    ∃ F n, Reach l B m F n ∧ s = (F*l.val^n)⁻¹ := by
  have v : 1 < (l.val:ℝ) := by exact_mod_cast hl
  have c : (l.val:ℝ)^m ≤ s⁻¹/B := by
    rw [le_div_iff₀ q,mul_comm]
    exact (le_inv_comm₀ (by positivity) p).mpr b
  obtain ⟨n,z,h⟩ := exists_nat_pow_near ((one_le_pow₀ v.le).trans c) v
  have i : m ≤ n := by
    by_contra! hn
    exact h.not_ge ((pow_le_pow_right₀ v.le (Nat.succ_le_of_lt hn)).trans c)
  rw [le_div_iff₀ q] at z
  rw [div_lt_iff₀ q,pow_succ] at h
  refine ⟨s⁻¹/l.val^n,n,⟨?_,?_,i⟩,?_⟩
  · rwa [le_div_iff₀ (by positivity),mul_comm]
  · rw [div_lt_iff₀ (by positivity)]
    exact h.trans_eq (by ring)
  rw [div_mul_cancel₀ _ (by positivity),inv_inv]

lemma reach_sequence (hl : 2 ≤ l.val) (v : ∀ i, 0 < a i) (z : Tendsto a atTop (𝓝[>] 0))
    {J : ℕ → ℝ} (q : ∀ j, 0 < J j) (d : ℕ → ℕ) :
    ∃ (S : ℕ → ℝ) (N φ : ℕ → ℕ), ∀ i,
      Reach l (J i) (d i) (S i) (N i) ∧ a (φ i) = (S i*l.val^(N i))⁻¹ := by
  have g (j) : ∃ F n i, Reach l (J j) (d j) F n ∧ a i = (F*l.val^n)⁻¹ := by
    have u := q j
    obtain ⟨i,y⟩ := ((tendsto_nhdsWithin_iff.mp z).1.eventually
      (ge_mem_nhds (by positivity : 0 < (J j*l.val^(d j))⁻¹))).exists
    obtain ⟨F,n,c,e⟩ := Reach.of_small hl (v i) u y
    exact ⟨F,n,i,c,e⟩
  choose S N φ h using g
  exact ⟨S,N,φ,h⟩

end
end YMCS.Torus.ObservationGrid
