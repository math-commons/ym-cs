import WOffsetFinite
/-! A strictly positive margin leaves room for the two site cuts and all rounding errors. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

def Cubic (N : Shape) := ∀ i, (N i).val = (N 2).val

def margin (a b x t : ℝ) :=
  min (min t (1-t)) (min (min (1/2-a) (1/2-b)) (min (x-b) (1-a-x)))

lemma margin_pos {a b x t : ℝ} (l : a < 1/2) (r : b < 1/2)
    (s : b < x) (w : x < 1-a) (y : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < margin a b x t := by
  simp only [margin,lt_min_iff,sub_pos]
  exact ⟨⟨y.1,y.2⟩,⟨l,r⟩,s,w⟩

lemma margin_rooms (P : StripFrame) (g : Cubic N) (l : EvenBox N) {R d u : ℤ} (p : 0 ≤ R)
    (w : (2*(R:ℝ)+4) / (N 2).val ≤ margin (a/(N 2).val:ℝ) (b/(N 2).val:ℝ)
      (d/(N 2).val:ℝ) (u/(N 2).val:ℝ)) :
    TimeRoom N R u ∧ StripFrame.Room P N a b R d := by
  have h : (0:ℝ) < (N 2).val := by exact_mod_cast (N 2).pos
  simp only [margin,le_min_iff] at w
  simp only [div_le_iff₀ h,sub_mul,one_mul,div_mul_cancel₀ _ h.ne'] at w
  obtain ⟨⟨x,y⟩,⟨v,w⟩,m,s⟩ := w
  have i : 2*R+4 ≤ u := by exact_mod_cast x
  have j : 2*R+4 ≤ ((N 2).val:ℤ)-u := by exact_mod_cast y
  have b₁ : 2*(2*R+4+a) ≤ ((N 2).val:ℤ) := by
    exact_mod_cast (show 2*(2*(R:ℝ)+4+a) ≤ ((N 2).val:ℝ) by linarith only [v])
  have b₂ : 2*(2*R+4+b) ≤ ((N 2).val:ℤ) := by
    exact_mod_cast (show 2*(2*(R:ℝ)+4+b) ≤ ((N 2).val:ℝ) by linarith only [w])
  have i' : 2*R+4 ≤ d-b := by exact_mod_cast m
  have j' : 2*R+4 ≤ ((N 2).val:ℤ)-a-d := by exact_mod_cast s
  obtain ⟨n,e⟩ := l 2
  unfold endIndex at e
  have cut : XJ.Cut N (n+1) := by unfold XJ.Cut;omega
  have cut' : XJ.Cut (P.grid N) (n+1) := (g (P.axes 2)).trans cut
  exact ⟨⟨p,n+1,cut,by omega,by omega,by omega⟩,
    ⟨p,n+1,cut',by omega,by omega,by omega,by omega⟩⟩

#print axioms margin_rooms

end YMCS.Torus.WilsonLoop.Time.Separation
