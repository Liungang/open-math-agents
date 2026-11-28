import Mathlib

/-!
# Lengths of the words in OEIS A288380

Clark Kimberling conjectured that the integer sequence below counts the letters in
the successive words of OEIS A288377. A pass scans the old word from left to right
and replaces disjoint occurrences. It copies an unmatched zero. The initial word
has index zero. The five given values determine the recurrence from index five.

Sources: https://oeis.org/A288380 and https://oeis.org/A288377.
Formalization: @Liungang, with OpenAI Codex.
-/

namespace OMA.S_oeis_a288380

/-- One pass of the substitution, using false for zero and true for one. -/
def rewriteWord : List Bool → List Bool
  | [] => []
  | [false] => [false]
  | false :: false :: xs => false :: false :: false :: true :: rewriteWord xs
  | false :: true :: xs => false :: true :: false :: rewriteWord xs
  | true :: xs => true :: false :: rewriteWord xs

/-- The word after n passes, starting from 00. -/
def word (n : ℕ) : List Bool := (rewriteWord^[n]) [false, false]

/-- The independently specified integer sequence A288380. -/
def a : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 7
  | 3 => 11
  | 4 => 20
  | n + 5 => 3 * a (n + 4) - 3 * a (n + 3) + 3 * a (n + 2) - 3 * a (n + 1) + a n

end OMA.S_oeis_a288380

/-!
A block consists of a one followed by at most four zeroes. Once a block begins,
a pass cannot consume any character on its left. The first three zeroes are
handled separately. Write B(k) for a one followed by k zeroes. Their images are

    B(0) -> B(1)               B(1) -> B(2)
    B(2) -> B(4) B(0)          B(3) -> B(4) B(1)
    B(4) -> B(4) B(3) B(0)

After the first pass the leading 000 is followed by B(0). In every subsequent
pass that header becomes 000 B(1). Thus every generated word has this form.

The lengths of the first six iterates of each individual block, of 000, and of
the seed 00 satisfy the stated linear identity by direct calculation. Since
rewriting respects these block boundaries at every iterate, lengths add and the
same identity holds for every generated word. The five initial values finish
the proof by strong induction.
-/

namespace OMA.S_oeis_a288380

def block (k : Fin 5) : List Bool := true :: List.replicate k.val false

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
  len 5 w = 3 * len 4 w - 3 * len 3 w + 3 * len 2 w - 3 * len 1 w + len 0 w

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
  | cons (k : Fin 5) {w : List Bool} (hw : Tail w) : Tail (block k ++ w)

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
    · exact Tail.cons 1 ih
    · exact Tail.cons 2 ih
    · exact Tail.cons 4 (Tail.cons 0 ih)
    · exact Tail.cons 4 (Tail.cons 1 ih)
    · exact Tail.cons 4 (Tail.cons 3 (Tail.cons 0 ih))

inductive Built : List Bool → Prop where
  | seed : Built [false, false]
  | header {w : List Bool} (hw : Tail w) : Built ([false, false, false] ++ w)

lemma built_step {w : List Bool} (hw : Built w) : Built (rewriteWord w) := by
  cases hw with
  | seed => exact Built.header (Tail.cons 0 Tail.nil)
  | header ht =>
    rw [rewrite_append _ (tail_starts ht)]
    exact Built.header (Tail.cons 1 (tail_step ht))

/- For each possible block, compute its six lengths and verify the integer identity. -/
set_option maxRecDepth 4096 in
lemma block_law (k : Fin 5) : Law (block k) := by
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
    ((word (n + 5)).length : ℤ) =
      3 * (word (n + 4)).length - 3 * (word (n + 3)).length
      + 3 * (word (n + 2)).length - 3 * (word (n + 1)).length + (word n).length := by
  simpa only [Law, len_word, Nat.add_zero] using built_law (word_built n)

end OMA.S_oeis_a288380

open OMA.S_oeis_a288380

theorem OMA.S_oeis_a288380.main : ∀ n : ℕ, ((word n).length : ℤ) = a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | n + 5 =>
      rw [length_recurrence, ih (n + 4) (by omega), ih (n + 3) (by omega),
        ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]
      rfl
