import AxisStrength
/-!
# Counting a square of modes and summing their positive contribution
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial

variable {x y p q s t r d z : ℝ} {N n i j m : ℕ}


def box (N : ℕ) := range N ×ˢ range N
def strip (m : ℕ) := Ico m (2*m) ×ˢ range m

lemma strip_size (m : ℕ) : (strip m).card = m*m := by
  simp [strip,Nat.card_Ico,two_mul]

lemma strip_le (e : 2*m ≤ N) : strip m ⊆ box N := by
  intro ij u
  obtain ⟨g,v⟩ := mem_product.mp u
  obtain ⟨_,w⟩ := mem_Ico.mp g
  refine mem_product.mpr ⟨mem_range.mpr (w.trans_le e),mem_range.mpr ?_⟩
  have := mem_range.mp v
  omega

lemma ratio (e : N = 8*m*n) (a : 0 < N) : (n:ℝ)*((m:ℝ)/N) = 1/8 := by
  have u : (N:ℝ) = 8*(m:ℝ)*n := by exact_mod_cast e
  field_simp
  linarith only [u]

lemma member (a : 0 < N) (b : 0 < m) (g : 8*m ≤ N) {ij : ℕ × ℕ} (h : ij ∈ strip m) :
    Band ((m:ℝ)/N) ((ij.1:ℝ)/N) ((ij.2:ℝ)/N) := by
  obtain ⟨w,u⟩ := mem_product.mp h
  obtain ⟨c,d⟩ := mem_Ico.mp w
  have t : 0 < (N:ℝ) := by positivity
  refine ⟨by positivity,?_,?_,?_,by positivity,?_⟩
  · field_simp
    exact_mod_cast (by omega : m*8 ≤ N)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast c) t.le
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast d.le) t.le
  exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_range.mp u).le) t.le

def sample (N n : ℕ) (ij : ℕ × ℕ) := mode ((ij.1:ℝ)/N) ((ij.2:ℝ)/N) N n

lemma lower_sum (e : N = 8*m*n) (a : 0 < m) (b : 0 < n) :
    (m:ℝ)^2 * ((m:ℝ)/N * exp (-12)/12) ≤ ∑ ij ∈ box N, sample N n ij := by
  have g : 8*m ≤ N := e.symm ▸ Nat.le_mul_of_pos_right _ b
  have h : 0 < N := by omega
  have w : ∑ _ ∈ strip m, (m:ℝ)/N * exp (-12)/12 ≤ ∑ ij ∈ strip m, sample N n ij :=
    sum_le_sum fun ij hi => (member h a g hi).contribution h (ratio e h).le
  rw [sum_const,strip_size,nsmul_eq_mul,Nat.cast_mul,← sq] at w
  exact w.trans (sum_le_sum_of_subset_of_nonneg (strip_le (by omega : 2*m ≤ N))
    (fun _ _ _ => mode_nn _ _ h _))

#print axioms strip_size
#print axioms strip_le
#print axioms ratio
#print axioms member
#print axioms lower_sum

end YMCS.Marked.FiniteLevel.MixedUV.Axial
