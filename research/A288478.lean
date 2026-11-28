import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Kimberling's iterate-length conjecture for A288478

The seed 00 has iteration index zero. Each pass reads the old word from left
to right, replaces disjoint occurrences of 00 by 0101 and each 1 by 110,
and copies an unmatched zero. Kimberling conjectured that the successive
lengths are A182780. We use that entry's integer recurrence and initial values.

Sources: https://oeis.org/A288478 and https://oeis.org/A182780.
Formalization: @Liungang, with OpenAI Codex.
-/

namespace OMA.S_oeis_a288478

/-- One replacement pass, with false denoting zero. -/
def rewriteWord : List Bool → List Bool
  | [] => []
  | [false] => [false]
  | false :: false :: xs => false :: true :: false :: true :: rewriteWord xs
  | false :: true :: xs => false :: true :: true :: false :: rewriteWord xs
  | true :: xs => true :: true :: false :: rewriteWord xs

/-- The n-th word starting from 00. -/
def word (n : ℕ) : List Bool := (rewriteWord^[n]) [false, false]

/-- A182780, using the recurrence given in the OEIS entry. -/
def a : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | n + 3 => 3 * a (n + 2) - a (n + 1) - a n

end OMA.S_oeis_a288478

/-!
Earlier proofs of the zero- and one-position conjectures A288479 and A288480
use this three-block decomposition. Here it yields the iterate-length identity.
See https://github.com/lefttosolve2/open-math-agents/pull/24960 and
https://github.com/lefttosolve2/open-math-agents/pull/24963.

Write B(k) for a one followed by k zeroes. After the first pass every word
consists of one leading zero followed by blocks B(0), B(1), B(2). A block
begins with a one, so the replacement pass cannot pair a zero across its
left boundary. The zero at the front stays fixed. The block images are

    B(0) -> B(0) B(1)
    B(1) -> B(0) B(2)
    B(2) -> B(0) B(2) B(1) B(0)

For the three blocks the length triples after zero, one, and two passes
are (1,3,7), (2,4,10), and (3,7,17). Each triple satisfies the Pell
recurrence. The fixed leading zero contributes a constant, so the full
word lengths satisfy the homogeneous recurrence with signature (3,-1,-1).
The proof verifies this last identity on each block and adds it across the
word, and checks the initial seed separately.
-/

namespace OMA.S_oeis_a288478

def block (k : Fin 3) : List Bool := true :: List.replicate k.val false

def Starts (w : List Bool) : Prop := w = [] ∨ ∃ t, w = true :: t

lemma rewrite_append {v : List Bool} (u : List Bool) (hv : Starts v) :
    rewriteWord (u ++ v) = rewriteWord u ++ rewriteWord v := by
  rcases hv with rfl | ⟨t, rfl⟩
  · simp [rewriteWord]
  · induction u using rewriteWord.induct <;> simp_all [rewriteWord]

lemma starts_rewrite {v : List Bool} (hv : Starts v) : Starts (rewriteWord v) := by
  rcases hv with rfl | ⟨t, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

lemma starts_iterate (j : ℕ) {v : List Bool} (hv : Starts v) :
    Starts ((rewriteWord^[j]) v) := by
  induction j with
  | zero => exact hv
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact starts_rewrite ih

lemma iterate_append (j : ℕ) (u : List Bool) {v : List Bool} (hv : Starts v) :
    (rewriteWord^[j]) (u ++ v) = (rewriteWord^[j]) u ++ (rewriteWord^[j]) v := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact rewrite_append _ (starts_iterate j hv)

def len (j : Nat) (w : List Bool) : Int := ((rewriteWord^[j]) w).length

def Law (w : List Bool) : Prop :=
  len 3 w = 3 * len 2 w - len 1 w - len 0 w

lemma len_append (j : ℕ) (u : List Bool) {v : List Bool} (hv : Starts v) :
    len j (u ++ v) = len j u + len j v := by
  simp [len, iterate_append j u hv]

lemma law_append {u v : List Bool} (hv : Starts v) (hu : Law u) (hw : Law v) :
    Law (u ++ v) := by
  unfold Law at *
  simp only [len_append _ _ hv]
  omega

inductive Tail : List Bool → Prop where
  | nil : Tail []
  | cons (k : Fin 3) {w : List Bool} (hw : Tail w) : Tail (block k ++ w)

lemma tail_starts {w : List Bool} (hw : Tail w) : Starts w := by
  cases hw with
  | nil => exact Or.inl rfl
  | cons k hw => exact Or.inr ⟨_, rfl⟩

lemma tail_step {w : List Bool} (hw : Tail w) : Tail (rewriteWord w) := by
  induction hw with
  | nil => exact Tail.nil
  | cons k hw ih =>
    rw [rewrite_append _ (tail_starts hw)]
    fin_cases k
    · exact Tail.cons 0 (Tail.cons 1 ih)
    · exact Tail.cons 0 (Tail.cons 2 ih)
    · exact Tail.cons 0 (Tail.cons 2 (Tail.cons 1 (Tail.cons 0 ih)))

inductive Built : List Bool → Prop where
  | seed : Built [false, false]
  | header {w : List Bool} (hw : Tail w) : Built ([false] ++ w)

lemma built_step {w : List Bool} (hw : Built w) : Built (rewriteWord w) := by
  cases hw with
  | seed => exact Built.header (Tail.cons 1 (Tail.cons 0 Tail.nil))
  | header ht =>
    rw [rewrite_append _ (tail_starts ht)]
    exact Built.header (tail_step ht)

lemma block_law (k : Fin 3) : Law (block k) := by
  fin_cases k <;> rfl

lemma tail_law {w : List Bool} (hw : Tail w) : Law w := by
  induction hw with
  | nil => rfl
  | cons k hw ih => exact law_append (tail_starts hw) (block_law k) ih

lemma built_law {w : List Bool} (hw : Built w) : Law w := by
  cases hw with
  | seed => rfl
  | header ht => exact law_append (tail_starts ht) (by rfl) (tail_law ht)

lemma word_built (n : ℕ) : Built (word n) := by
  induction n with
  | zero => exact Built.seed
  | succ n ih =>
    change Built ((rewriteWord^[n + 1]) [false, false])
    rw [Function.iterate_succ_apply']
    exact built_step ih

lemma len_word (j n : ℕ) : len j (word n) = ((word (n + j)).length : ℤ) := by
  simp only [len, word, Nat.add_comm n j, Function.iterate_add_apply]

lemma length_recurrence (n : ℕ) :
    ((word (n + 3)).length : ℤ) =
      3 * (word (n + 2)).length - (word (n + 1)).length - (word n).length := by
  simpa only [Law, len_word, Nat.add_zero] using built_law (word_built n)

end OMA.S_oeis_a288478

open OMA.S_oeis_a288478

theorem OMA.S_oeis_a288478.main : ∀ n : ℕ, ((word n).length : ℤ) = a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => rfl
    | n + 3 =>
      rw [length_recurrence, ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]
      rfl
