import NoiseBlock

/-!
# A transported clover leaf is a cyclic four-link word, including wraparound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Angular Real
open YMCS.Torus.Vacuum.Slice renaming normal → noiseNorm, normal_pos → noiseNorm_pos
open YMCS.Torus.Vacuum.Slice (cont_factor)
variable {M : Shape} {s b c d R C : ℝ}
variable {f g : Field M → ℂ}
variable {T : Finset (Site M × Axis)}
open Matrix
variable {D E : Field M → Block} {G H : Field M → SU}
open YMCS.Ward.Path
open YMCS.Torus.Vacuum.Comparison
variable {x : Site M}


def cycleFour (a b c d : SU) (s t : Bool) :=
  if s then (if t then c*d*a*b else b*c*d*a)
  else (if t then d*a*b*c else a*b*c*d)

lemma leaf_four (U : Field M) (x : Site M) (i j : Axis) (s t : Bool) :
    let z := Torus.back (Torus.back x j t) i s
    leaf U x i j s t = cycleFour (U (z,i)) (U (Torus.step z i,j))
      (U (Torus.step z j,i))⁻¹ (U (z,j))⁻¹ s t := by
  cases s <;> cases t <;>
    simp only [leaf,Torus.path,face,cycleFour,Bool.false_eq_true,if_false,if_true,Torus.back,Torus.step,
      sub_add_cancel] <;> group

lemma cycle_poly {Z W : Field M → SU} (p : 0 ≤ R)
    (a : PathPoly T R R G) (b : PathPoly T R R H)
    (c : PathPoly T R R Z) (d : PathPoly T R R W) (s t : Bool) :
    PathPoly T R (8*R^4) (fun V => cycleFour (G V) (H V) (Z V) (W V) s t) := by
  cases s <;> cases t
  · exact four_links p a b c d
  · exact four_links p d a b c
  · exact four_links p b c d a
  · exact four_links p c d a b

def nearLinks (x : Site M) :=
  univ.filter fun e : Site M × Axis => dist (locate e.1) (locate x) ≤ 3

lemma leaf_poly (x : Site M) (i j : Axis) (s t : Bool) (h : 0 ≤ R) :
    PathPoly (nearLinks x) R (8*R^4) (fun V => leaf V x i j s t) := by
  let u := Torus.back x j t
  let z := Torus.back u i s
  have b : dist (locate u) (locate x) ≤ 1 := back_bound _ _ _
  have c : dist (locate z) (locate x) ≤ 2 := (dist_triangle _ (locate u) _).trans
    ((add_le_add (back_bound _ _ _) b).trans_eq (by norm_num))
  have a (k) : dist (locate (Torus.step z k)) (locate x) ≤ 3 :=
    (dist_triangle _ (locate z) _).trans ((add_le_add
      (show dist (locate (Torus.step z k)) (locate z) ≤ 1 by
        rw [dist_comm]; exact WilsonFree.step_len _ _) c).trans_eq (by norm_num))
  have v (k) : (z,k) ∈ nearLinks x := mem_filter.mpr ⟨mem_univ _,c.trans (by norm_num)⟩
  have w (r k) : (Torus.step z r,k) ∈ nearLinks x := mem_filter.mpr ⟨mem_univ _,a _⟩
  simp only [leaf_four]
  exact cycle_poly h (path_single R (v i)) (path_single R (w i j))
    (path_single R (w j i)).inv (path_single R (v j)).inv s t

lemma sine_poly (x : Site M) (i j : Axis) (s t : Bool) (h : 0 ≤ R) :
    BlockPoly (nearLinks x) R (16*R^4) (fun V => leafSine (leaf V x i j s t)) := by
  have a := leaf_poly x i j s t h
  rw [show 16*R^4 = 8*R^4 + 8*R^4 by ring]
  exact BlockPoly.sub a a.inv

lemma clover_poly (x : Site M) (i : Axis) (h : 0 ≤ R) :
    BlockPoly (nearLinks x) R (8*R^4) (fun V => clover V x i) := by
  have c := blocks_sum univ fun (s : Bool) _ => blocks_sum univ fun (t : Bool) _ =>
    sine_poly x (i+1) (i+2) s t h
  have p := c.scale (8*Complex.I)⁻¹
  rw [norm_inv,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,card_univ,
    Fintype.card_bool,Nat.cast_ofNat] at p
  rw [show 8*R^4 = (8:ℝ)⁻¹*(2*(2*(16*R^4))) by ring]
  exact p

lemma clover_word (x : Site M) (p : Label) (h : 0 ≤ R) :
    LinkPoly (nearLinks x) R (128*R^8) (fun V => Y 1 V x p) := by
  have a := ((clover_poly x p.val.1 h).mul (clover_poly x p.val.2 h) h).trace.scale
    (((1:ℝ):ℂ)/2)
  rw [Complex.ofReal_one,norm_div,norm_one,Complex.norm_ofNat] at a
  rw [show 128*R^8 = 1/2*(2*(2*(8*R^4*(8*R^4)))) by ring]
  simpa only [Y,Complex.ofReal_one] using a

theorem clover_noise :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ R : ℝ, 0 ≤ R →
      ∀ (M : Shape) (x : Site M) (p : Label),
      LinkPoly (nearLinks x) R (C * R^8 / s)
        (fun W => averaged s (fun V => Y 1 V x p) W - Y 1 W x p) := by
  obtain ⟨C,q,a⟩ := noise_defect
  refine ⟨128*4^8*4*C,by positivity,?_⟩
  intro s y R h M x p
  have e : 0 < s := zero_lt_one.trans_le y
  exact (noise_analytic (a s y) (by positivity)
    (clover_word x p (show 0 ≤ 4*R by positivity))).lift (le_of_eq (by ring))

#print axioms leaf_four
#print axioms cycle_poly
#print axioms leaf_poly
#print axioms sine_poly
#print axioms clover_poly
#print axioms clover_word
#print axioms clover_noise

end YMCS.Marked.XJ.Match.Compatible
