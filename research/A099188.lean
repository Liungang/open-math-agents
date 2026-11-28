import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shortest lattice paths in OEIS A099188

David W. Wilson conjectured in 2005 that the least length of a polygonal
path from (0, 0) to (n, n) with lattice vertices and integer edge lengths
is twice the ceiling of n / √2. See https://oeis.org/A099188.

The proof characterizes attainable triples (x, y, t) by the distance bound
and the parity of t - x - y. After taking absolute values of x and y,
axis-parallel edges suffice when x + y ≤ t. Otherwise the integral
involution in `Path.reflect` preserves the cone and decreases t. Applying
the involution again sends an edge decomposition back to the original point.

The characterization also follows from the extremal/sporadic decomposition
and the dimension-three classification in Jesús A. De Loera, Brittney
Marsters, Luze Xu and Shixuan Zhang, “Integer Points in Arbitrary Convex
Cones: The Case of the PSD and SOC Cones”, §3, Theorem 5 and Corollary 2
(pp. 18–19), https://www.math.ucdavis.edu/~deloera/IPCO2024.pdf.
In dimension three the primitive sporadic orbit contains (0, 0, 1) and
has odd quadratic norm. An even-parity residual multiple must therefore
have even coefficient. Two copies of (0, 0, 1) split into opposite unit
steps, and the cone isometries carry these to integral boundary steps.
The direct descent below proves the required case independently.
-/

namespace OMA.S_oeis_a099188

/-- An integer displacement (x,y) attained by a finite polygonal path of
total length t. An edge of integer length l has squared displacement l². -/
inductive Path : ℤ → ℤ → ℤ → Prop
  | zero : Path 0 0 0
  | edge (x y l : ℤ) (hl : 0 ≤ l) (h : x ^ 2 + y ^ 2 = l ^ 2) : Path x y l
  | join {x y t u v s : ℤ} : Path x y t → Path u v s → Path (x + u) (y + v) (t + s)

private lemma square_mod_two (x : ℤ) : x^2 % 2 = x % 2 := by
  obtain h | h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  all_goals
    rw [pow_two, Int.mul_emod, h]
    decide

lemma Path.bounds {x y t : ℤ} (p : Path x y t) :
    0 ≤ t ∧ x^2 + y^2 ≤ t^2 ∧ (t-x-y)%2 = 0 := by
  induction p with
  | zero => decide
  | edge x y t ht he =>
    have hp := congrArg (fun z : ℤ => z % 2) he
    change (x^2 + y^2) % 2 = t^2 % 2 at hp
    rw [Int.add_emod, square_mod_two, square_mod_two, square_mod_two] at hp
    exact ⟨ht, he.le, by omega⟩
  | @join x y t u v s _ _ ih₁ ih₂ =>
    obtain ⟨ht, hc, hp⟩ := ih₁
    obtain ⟨hs, hd, hq⟩ := ih₂
    refine ⟨add_nonneg ht hs, ?_, by omega⟩
    have hprod : (x^2 + y^2) * (u^2 + v^2) ≤ t^2 * s^2 :=
      mul_le_mul hc hd (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have hdot : (x*u+y*v)^2 ≤ (t*s)^2 := by
      nlinarith only [hprod, sq_nonneg (x*v-y*u)]
    have hts := mul_nonneg ht hs
    have hu : x*u+y*v ≤ t*s := by
      by_contra! h
      have hf := mul_pos (sub_pos.mpr h) (show 0 < (x*u+y*v) + t*s by linarith)
      nlinarith only [hdot, hf]
    nlinarith only [hc, hd, hu]

lemma reflected_nonneg {x y t : ℤ} (ht : 0 ≤ t) (h : x ^ 2 + y ^ 2 ≤ t ^ 2) :
    0 ≤ 3*t - 2*x - 2*y := by
  by_contra! neg
  have hprod : 0 < (2*x+2*y-3*t) * (2*x+2*y+3*t) := mul_pos (by omega) (by omega)
  nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]

lemma Path.reflect {x y t : ℤ} (p : Path x y t) :
    Path (2*t-x-2*y) (2*t-2*x-y) (3*t-2*x-2*y) := by
  induction p with
  | zero => exact Path.zero
  | edge x y l hl h =>
    apply Path.edge _ _ _ (reflected_nonneg hl h.le)
    nlinarith
  | join _ _ ih jh =>
    convert Path.join ih jh using 1 <;> ring

lemma Path.flipX {x y t : ℤ} (p : Path x y t) : Path (-x) y t := by
  induction p with
  | zero => exact Path.zero
  | edge x y l hl h => exact Path.edge _ _ _ hl (by simpa using h)
  | join _ _ ih jh => simpa only [neg_add_rev, add_comm] using Path.join ih jh

lemma Path.flipY {x y t : ℤ} (p : Path x y t) : Path x (-y) t := by
  induction p with
  | zero => exact Path.zero
  | edge x y l hl h => exact Path.edge _ _ _ hl (by simpa using h)
  | join _ _ ih jh => simpa only [neg_add_rev, add_comm] using Path.join ih jh

lemma path_chamber {x y t : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ t)
    (hpar : (t-x-y)%2 = 0) : Path x y t := by
  let k := (t-x-y)/2
  have hk : 0 ≤ k := by dsimp [k]; omega
  have hxstep := Path.edge x 0 x hx (by ring)
  have hystep := Path.edge 0 y y hy (by ring)
  have hplus := Path.edge k 0 k hk (by ring)
  have hminus := Path.edge (-k) 0 k hk (by ring)
  have p := Path.join (Path.join hxstep hystep) (Path.join hplus hminus)
  convert p using 1 <;> dsimp [k] <;> omega

lemma path_of_cone (x y t : ℤ) (ht : 0 ≤ t) (hc : x^2+y^2 ≤ t^2)
    (hp : (t-x-y)%2 = 0) : Path x y t := by
  induction he : t.toNat using Nat.strong_induction_on generalizing x y t with
  | h m ih =>
    have habs : |x| ^ 2 + |y| ^ 2 ≤ t ^ 2 := by simpa using hc
    have hpabs : (t-|x|-|y|)%2 = 0 := by
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
        simp [abs_of_nonneg, abs_of_nonpos, hx, hy] <;> omega
    have hu : Path |x| |y| t := by
      by_cases hxy : |x|+|y| ≤ t
      · exact path_chamber (abs_nonneg _) (abs_nonneg _) hxy hpabs
      · let a := |x|
        let b := |y|
        let u := 2*t-a-2*b
        let v := 2*t-2*a-b
        let z := 3*t-2*a-2*b
        have hz : 0 ≤ z := reflected_nonneg ht habs
        have hlt : z.toNat < m := by dsimp [z, a, b]; omega
        have huv : u^2+v^2 ≤ z^2 := by
          dsimp [u, v, z, a, b]
          nlinarith [habs]
        have hpar : (z-u-v)%2 = 0 := by dsimp [z, u, v, a, b]; omega
        have p := (ih z.toNat hlt u v z hz huv hpar rfl).reflect
        convert p using 1 <;> dsimp [u,v,z,a,b] <;> ring
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · simpa [abs_of_nonneg hx, abs_of_nonneg hy] using hu
    · simpa [abs_of_nonneg hx, abs_of_nonpos hy] using hu.flipY
    · simpa [abs_of_nonpos hx, abs_of_nonneg hy] using hu.flipX
    · simpa [abs_of_nonpos hx, abs_of_nonpos hy] using hu.flipX.flipY

/- For an even nonnegative length 2k, the squared distance bound is exactly
the unsquared bound on the integer half-length k. -/
lemma half_diagonal_iff (n : ℕ) (k : ℤ) (hk : 0 ≤ k) :
    (n : ℤ)^2 + (n : ℤ)^2 ≤ (2 * k)^2 ↔ (n : ℝ) / Real.sqrt 2 ≤ k := by
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ hs, ← sq_le_sq₀ (Nat.cast_nonneg n) (mul_nonneg hk' hs.le)]
  rw [mul_pow (k : ℝ) (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · intro h
    have hr : (n : ℝ)^2 + (n : ℝ)^2 ≤ (2 * (k : ℝ))^2 := by exact_mod_cast h
    nlinarith
  · intro h
    have hr : (n : ℝ)^2 + (n : ℝ)^2 ≤ (2 * (k : ℝ))^2 := by nlinarith
    exact_mod_cast hr

lemma shortest_diagonal (n : ℕ) :
    IsLeast {t : ℤ | Path (n : ℤ) n t} (2 * ⌈(n : ℝ) / Real.sqrt 2⌉) := by
  let k : ℤ := ⌈(n : ℝ) / Real.sqrt 2⌉
  have hceil : (n : ℝ) / Real.sqrt 2 ≤ k := Int.le_ceil _
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) / Real.sqrt 2 :=
    div_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)
  have hk : 0 ≤ k := by exact_mod_cast hnonneg.trans hceil
  constructor
  · apply path_of_cone
    · change 0 ≤ 2 * k
      omega
    · exact (half_diagonal_iff n k hk).2 hceil
    · omega
  · intro t ht
    obtain ⟨ht0, hdist, hpar⟩ := Path.bounds ht
    have heven : t = 2 * (t / 2) := by omega
    have hhalf : 0 ≤ t / 2 := by omega
    have hdist' : (n : ℤ)^2 + (n : ℤ)^2 ≤ (2 * (t / 2))^2 := by
      rwa [← heven]
    have hle : k ≤ t / 2 := Int.ceil_le.2 ((half_diagonal_iff n _ hhalf).1 hdist')
    change 2 * k ≤ t
    omega

theorem main : ∀ n : ℕ,
    IsLeast {t : ℤ | Path (n : ℤ) n t} (2 * ⌈(n : ℝ) / Real.sqrt 2⌉) :=
  shortest_diagonal

end OMA.S_oeis_a099188
