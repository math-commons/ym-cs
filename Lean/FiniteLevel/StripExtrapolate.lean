import NormalizedStrip
/-!
# Extrapolation for two rectangles with truncated transverse spectra
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

variable {r L n : ℕ} {δ α : ℝ}

lemma between_heads (a b : ℕ → ℝ) (pa : ∀ i, |a i| ≤ 1) (pb : ∀ i, |b i| ≤ 1)
    (d : 0 ≤ δ)
    (h : ∀ j < 2*r, |headMass a r (L+j) - headMass b r (L+j)| ≤ δ) (j : ℕ) :
    |headMass a r (L+j) - headMass b r (L+j)| ≤ 3^j * δ := by
  let s := (range r).disjSum (range r)
  let c := Sum.elim (fun i => a i ^ L) (fun i => -(b i ^ L))
  let z := Sum.elim a b
  have eq (m : ℕ) : atoms s c z m = headMass a r (L+m) - headMass b r (L+m) := by
    simp [s,atoms,sum_disjSum,z,c,headMass,power,pow_add,sub_eq_add_neg]
  have u (i : ℕ ⊕ ℕ) (_ : i ∈ s) : |z i| ≤ 1 := by
    cases i with
    | inl i => exact pa i
    | inr i => exact pb i
  rw [← eq]
  refine extrapolate s c z u d (fun m e => ?_) _
  rw [eq]
  apply h
  simpa [s,two_mul] using e

lemma transport (F G : ℕ → ℝ) (a b : ℕ → ℝ)
    (pa : ∀ i, |a i| ≤ 1) (pb : ∀ i, |b i| ≤ 1)
    (d : 0 ≤ δ) (e : 0 ≤ α)
    (u : ∀ i, |F (L+i) - headMass a r (L+i)| ≤ δ)
    (v : ∀ i, |G (L+i) - headMass b r (L+i)| ≤ δ)
    (k : ∀ i < 2*r, |F (L+i) - G (L+i)| ≤ α) (j : ℕ) :
    |F (L+j) - G (L+j)| ≤ 3^j * (α+2*δ) + 2*δ := by
  have h (i : ℕ) (p : i < 2*r) :
      |headMass a r (L+i) - headMass b r (L+i)| ≤ α + 2*δ := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp (u i)).1,(abs_le.mp (u i)).2,
      (abs_le.mp (v i)).1,(abs_le.mp (v i)).2,(abs_le.mp (k i p)).1,(abs_le.mp (k i p)).2]
  have z := abs_le.mp (between_heads a b pa pb (by positivity) h j)
  rw [abs_le]
  constructor <;> linarith only [z.1,z.2,(abs_le.mp (u j)).1,(abs_le.mp (u j)).2,
    (abs_le.mp (v j)).1,(abs_le.mp (v j)).2]

lemma transport_odd (F P : ℕ → ℝ) (a : ℕ → ℝ)
    (pa : ∀ i, 0 ≤ a i) (qa : ∀ i, a i ≤ 1)
    (d : 0 ≤ δ) (e : 0 ≤ α)
    (u : ∀ i, |F (L+i) - headMass a r (L+i)| ≤ δ)
    (v : Spectator (fun n => P (L+n)))
    (k : ∀ i < 2*r, |F (L+i) - P (L+i)| ≤ α) (j : ℕ) :
    F (L+j) - P (L+j) ≤ 3^j * (α+δ) + δ := by
  let c := fun i => a i ^ L
  have eq (m : ℕ) : atoms (range r) c a m = headMass a r (L+m) := by
    simp [atoms,c,headMass,power,pow_add]
  have h (i : ℕ) (p : i < 2*(range r).card) :
      |atoms (range r) c a i - P (L+i)| ≤ α + δ := by
    rw [card_range] at p
    rw [eq,abs_le]
    constructor <;> linarith only [(abs_le.mp (u i)).1,(abs_le.mp (u i)).2,
      (abs_le.mp (k i p)).1,(abs_le.mp (k i p)).2]
  have z := below_atoms _ c a (fun i _ => pa i) (fun i _ => qa i) v (by positivity) h j
  rw [eq] at z
  linarith only [z,(abs_le.mp (u j)).2]

#print axioms between_heads
#print axioms transport
#print axioms transport_odd

end FiveBox
end YMCS.Marked.FiniteLevel
