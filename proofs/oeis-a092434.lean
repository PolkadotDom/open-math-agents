import OMAStatements.S_oeis_a092434
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

section

namespace Layman

open OMA.S_oeis_a092434

abbrev Word (n : ℕ) := Fin n → Fin 3

def IsFixed {n : ℕ} (w : Word n) : Prop :=
  ∀ i : Fin n, entry (extend w) i.val 0 = (w i).val

def AllEven {n : ℕ} (w : Word n) : Prop := ∀ i : Fin n, (w i).val ≠ 1

def append {n : ℕ} (w : Word n) (x : Fin 3) : Word (n + 1) :=
  Fin.snoc (α := fun _ => Fin 3) w x

def appendPair {n : ℕ} (w : Word n) (xy : Fin 3 × Fin 3) : Word (n + 2) :=
  append (append w xy.1) xy.2

end Layman

end

section

open OMA.S_oeis_a092434

namespace Layman

theorem extend_lt_three {n : ℕ} (w : Fin n → Fin 3) (i : ℕ) : extend w i < 3 := by
  unfold extend
  split
  · exact Fin.isLt _
  · decide

theorem extend_snoc_lt {n : ℕ} (w : Fin n → Fin 3) (x : Fin 3) {i : ℕ} (h : i < n) :
    extend (Fin.snoc (α := fun _ => Fin 3) w x) i = extend w i := by
  have hi : i < n+1 := by omega
  simp only [extend, hi, h, dite_true]
  change (Fin.snoc (α := fun _ => Fin 3) w x (⟨i,h⟩ : Fin n).castSucc).val = _
  rw [Fin.snoc_castSucc]

theorem extend_snoc_eq {n : ℕ} (w : Fin n → Fin 3) (x : Fin 3) :
    extend (Fin.snoc (α := fun _ => Fin 3) w x) n = x.val := by
  simp only [extend, Nat.lt_succ_self, dite_true]
  change (Fin.snoc (α := fun _ => Fin 3) w x (Fin.last n)).val = x.val
  rw [Fin.snoc_last]

theorem extend_snoc_update {n : ℕ} (w : Fin n → Fin 3) (x : Fin 3) :
    extend (Fin.snoc (α := fun _ => Fin 3) w x) = Function.update (extend w) n x.val := by
  funext i
  rcases lt_trichotomy i n with h | rfl | h
  · rw [extend_snoc_lt w x h, Function.update_of_ne h.ne]
  · rw [extend_snoc_eq, Function.update_self]
  · rw [Function.update_of_ne h.ne']
    have h' : ¬ i < n + 1 := by omega
    simp [extend, h', Nat.not_lt_of_ge h.le]

/-- Entries agree whenever the input streams agree on the interval used by that entry. -/
theorem entry_congr_segment {s t : ℕ → ℕ} (r i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+r → s j = t j) : entry s r i = entry t r i := by
  induction r generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ r ih =>
    simp only [entry]
    rw [ih i (by intro j hj hj'; exact h j hj (by omega)),
        ih (i+1) (by intro j hj hj'; exact h j (by omega) (by omega))]

/-- Fixedness and the absence of ones are tested entirely inside the finite word. -/
theorem fixed_iff_stream {n : ℕ} (w : Word n) :
    IsFixed w ↔ ∀ i < n, entry (extend w) i 0 = extend w i := by
  constructor
  · intro h i hi
    simpa only [extend, hi, dite_true] using h ⟨i, hi⟩
  · intro h i
    simpa only [extend, i.isLt, dite_true] using h i.val i.isLt

theorem even_iff_stream {n : ℕ} (w : Word n) :
    AllEven w ↔ ∀ i < n, extend w i ≠ 1 := by
  constructor
  · intro h i hi
    simpa only [extend, hi, dite_true] using h ⟨i, hi⟩
  · intro h i
    simpa only [extend, i.isLt, dite_true] using h i.val i.isLt

theorem fixed_of_snoc {n : ℕ} (w : Word n) (x : Fin 3)
    (h : IsFixed (append w x)) : IsFixed w := by
  apply (fixed_iff_stream w).2
  intro i hi
  have hseg : entry (extend (append w x)) i 0 = entry (extend w) i 0 :=
    entry_congr_segment _ _ (by
      intro j _ hj
      exact extend_snoc_lt w x (by omega))
  rw [← hseg, ← extend_snoc_lt w x hi]
  exact (fixed_iff_stream (append w x)).1 h i (by omega)

theorem extend_appendPair {n : ℕ} (w : Word n) (xy : Fin 3 × Fin 3) :
    extend (appendPair w xy) =
      Function.update (Function.update (extend w) n xy.1.val) (n+1) xy.2.val := by
  unfold appendPair append
  rw [extend_snoc_update, extend_snoc_update]

end Layman

end

section

namespace Layman

open OMA.S_oeis_a092434
open Classical

noncomputable def count {α : Type*} [Fintype α] (P : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

noncomputable def C (n : ℕ) : ℕ := count (@IsFixed n)
noncomputable def E (n : ℕ) : ℕ := count (fun w : Word n => IsFixed w ∧ AllEven w)

theorem fixedCount_eq_C (n : ℕ) : fixedCount n = C n := by
  classical
  unfold C count fixedCount
  congr 1
  ext w
  simp [IsFixed]

private def snocEquiv (n : ℕ) : Word n × Fin 3 ≃ Word (n + 1) :=
  (Equiv.prodComm ..).trans <| Fin.snocEquiv (fun _ => Fin 3)

private def snocPairEquiv (n : ℕ) : Word n × (Fin 3 × Fin 3) ≃ Word (n + 2) :=
  (Equiv.prodAssoc ..).symm.trans <|
    ((snocEquiv n).prodCongr (Equiv.refl _)).trans (snocEquiv (n + 1))

private theorem count_as_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    count P = ∑ a, if P a then 1 else 0 := by
  classical
  unfold count
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a <;> simp [h]

theorem C_zero : C 0 = 1 := by
  simp [C, count_as_sum, IsFixed]

theorem E_zero : E 0 = 1 := by
  simp [E, count_as_sum, IsFixed, AllEven]

private theorem count_prod {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β ≃ γ) (P : γ → Prop) :
    count P = ∑ a, count (fun b => P (e (a,b))) := by
  classical
  simp only [count_as_sum]
  rw [← e.sum_comp (fun x => if P x then 1 else 0), Fintype.sum_prod_type]

private theorem count_extension {n : ℕ} {β γ : Type*} [Fintype β] [Fintype γ]
    (e : Word n × β ≃ γ) (P : γ → Prop) (base extra : ℕ)
    (hered : ∀ w x, P (e (w,x)) → IsFixed w)
    (fiber : ∀ w, IsFixed w → count (fun x => P (e (w,x))) =
      if AllEven w then base + extra else base) :
    count P = base * C n + extra * E n := by
  classical
  rw [count_prod e P]
  simp only [C, E, count_as_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : IsFixed w
  · have h := fiber w hw
    rw [count_as_sum] at h
    by_cases he : AllEven w <;> simpa [hw,he] using h
  · have bad : ∀ x : β, ¬ P (e (w,x)) := fun x hp => hw (hered w x hp)
    simp [bad,hw]

theorem one_count_recurrence (m : ℕ)
    (hered : ∀ w : Word (2*m), ∀ a, IsFixed (append w a) → IsFixed w)
    (fiber : ∀ w : Word (2*m), IsFixed w → count (fun a => IsFixed (append w a)) =
      if AllEven w then 3 else 2) :
    C (2*m+1) = 2 * C (2*m) + E (2*m) := by
  simpa [C] using count_extension (snocEquiv (2*m)) IsFixed 2 1 hered fiber

theorem pair_count_recurrence (m : ℕ)
    (hered : ∀ {n}, ∀ w : Word n, ∀ a, IsFixed (append w a) → IsFixed w)
    (fiber : ∀ w : Word (2*m), IsFixed w → count (fun xy => IsFixed (appendPair w xy)) =
      if AllEven w then 4 else 2) :
    C (2*m+2) = 2 * C (2*m) + 2 * E (2*m) := by
  apply count_extension (snocPairEquiv (2*m)) IsFixed 2 2 _ fiber
  exact fun w xy h => hered w xy.1 (hered (append w xy.1) xy.2 h)

theorem even_count_recurrence (m : ℕ)
    (hered : ∀ {n}, ∀ w : Word n, ∀ a, IsFixed (append w a) → IsFixed w)
    (fiber : ∀ w : Word (2*m), IsFixed w → count (fun xy =>
      IsFixed (appendPair w xy) ∧ AllEven (appendPair w xy)) = if AllEven w then 2 else 0) :
    E (2*m+2) = 2 * E (2*m) := by
  have h := count_extension (snocPairEquiv (2*m)) (fun w => IsFixed w ∧ AllEven w) 0 2
    (fun w xy h => hered w xy.1 (hered (append w xy.1) xy.2 h.1)) fiber
  simpa [E] using h

end Layman

end

section

namespace Layman

/-- Entry at horizontal position `i` after taking `r` binary differences. -/
def bitEntry (w : Nat → Bool) : Nat → Nat → Bool
  | 0, i => w i
  | r + 1, i => xor (bitEntry w r i) (bitEntry w r (i+1))

/-- Left edge of the binary difference triangle. -/
def B (w : Nat → Bool) (i : Nat) : Bool := bitEntry w i 0

private theorem xor_cancel (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> decide

private theorem xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_middle (a b c : Bool) : xor (xor a b) (xor b c) = xor a c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem xor_congr {a b c d : Bool} (h : a = c) (k : b = d) :
    xor a b = xor c d := by rw [h, k]

private theorem xor_swap_eq {a b c d : Bool} (h : xor a b = xor c d) :
    xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem bitEntry_xor (w v : Nat → Bool) (r i : Nat) :
    bitEntry (fun i => xor (w i) (v i)) r i =
      xor (bitEntry w r i) (bitEntry v r i) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    simp only [bitEntry, ih]
    exact xor_four _ _ _ _

theorem B_xor (w v : Nat → Bool) :
    B (fun i => xor (w i) (v i)) = fun i => xor (B w i) (B v i) :=
  funext (fun i => bitEntry_xor w v i 0)

/-- Taking the left edge a second time transposes the two indices in the triangle. -/
theorem bitEntry_edge (w : Nat → Bool) (r i : Nat) :
    bitEntry (B w) r i = bitEntry w i r := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp only [bitEntry, ih, xor_cancel]

theorem B_involutive (w : Nat → Bool) : B (B w) = w :=
  funext (fun i => bitEntry_edge w i 0)

private theorem bitEntry_double (w : Nat → Bool) (r i offset : Nat) :
    bitEntry w (2*r) (2*i+offset) = bitEntry (fun k => w (2*k+offset)) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega]
    simp only [bitEntry, xor_middle]
    rw [show 2*i+offset+1+1 = 2*(i+1)+offset by omega, ih i, ih (i+1)]

theorem B_even (w : Nat → Bool) (j : Nat) :
    B w (2*j) = B (fun i => w (2*i)) j := by
  simpa only [B, Nat.mul_zero, Nat.add_zero] using bitEntry_double w j 0 0

theorem B_odd (w : Nat → Bool) (j : Nat) :
    B w (2*j+1) = B (fun i => xor (w (2*i)) (w (2*i+1))) j := by
  change xor (bitEntry w (2*j) 0) (bitEntry w (2*j) 1) = _
  rw [B_xor]
  have h₀ := B_even w j
  have h₁ := bitEntry_double w j 0 1
  exact xor_congr h₀ h₁

private theorem entries_congr {w v : Nat → Bool} (r i : Nat)
    (h : ∀ k, i ≤ k → k ≤ i+r → w k = v k) : bitEntry w r i = bitEntry v r i := by
  induction r generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ r ih =>
    exact xor_congr (ih i (by intro k a b; exact h k (by omega) (by omega)))
                        (ih (i+1) (by intro k a b; exact h k (by omega) (by omega)))

theorem B_congr_prefix {w v : Nat → Bool} (j : Nat) (h : ∀ i, i ≤ j → w i = v i) :
    B w j = B v j :=
  entries_congr j 0 (by intro k _ hk; exact h k (by omega))

private theorem bitEntry_false (r i : Nat) : bitEntry (fun _ => false) r i = false := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [bitEntry, ih]

@[simp] theorem B_false (i : Nat) : B (fun _ => false) i = false := bitEntry_false i 0

@[simp] theorem B_zero (w : Nat → Bool) : B w 0 = w 0 := rfl

private theorem last_entry {w : Nat → Bool} (r i : Nat)
    (h : ∀ k, i ≤ k → k < i+r → w k = false) :
    bitEntry w r i = w (i+r) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    have he : bitEntry w r i = false :=
      (entries_congr (v := fun _ => false) r i
        (by intro k hi hk; exact h k hi (by omega))).trans (bitEntry_false r i)
    rw [bitEntry, he, ih (i+1) (by intro k hi hk; exact h k (by omega) (by omega))]
    simp [show i+1+r = i+(r+1) by omega]

/-- Given the prefix before position `j`, the last bit enters `B w j` by XOR. -/
theorem B_diag {w v : Nat → Bool} (j : Nat) (h : ∀ i, i < j → w i = v i) :
    xor (B w j) (w j) = xor (B v j) (v j) := by
  have hxor : B (fun i => xor (w i) (v i)) j = xor (w j) (v j) := by
    simpa only [B, Nat.zero_add] using
      last_entry (w := fun i => xor (w i) (v i)) j 0
        (by intro k _ hk; simp [h k (by omega)])
  rw [B_xor] at hxor
  exact xor_swap_eq hxor

end Layman

end

section

namespace Layman

def BFixed (n : Nat) (w : Nat → Bool) : Prop := ∀ i < n, B w i = w i

theorem BFixed.congr {n : Nat} {w v : Nat → Bool} (h : BFixed n w)
    (hpre : ∀ i < n, w i = v i) : BFixed n v := by
  intro i hi
  rw [← B_congr_prefix i (fun j hj => hpre j (by omega)), h i hi, hpre i hi]

theorem BFixed.mono {n k : Nat} {w : Nat → Bool} (h : BFixed n w) (hk : k ≤ n) :
    BFixed k w := fun i hi => h i (by omega)

private def evenBits (w : Nat → Bool) (i : Nat) := w (2*i)
private def oddBits (w : Nat → Bool) (i : Nat) := w (2*i+1)

/-- The even bit forced by the next odd-index equation. Its value depends only
on the strictly earlier odd positions. -/
def pivot (m : Nat) (w : Nat → Bool) := xor (B (oddBits w) m) (oddBits w m)

theorem pivot_congr {w v : Nat → Bool} (m : Nat) (h : ∀ i < 2*m, w i = v i) :
    pivot m w = pivot m v := B_diag m (fun i hi => h (2*i+1) (by omega))

theorem pivot_zero_prefix {m : Nat} {w : Nat → Bool} (h : ∀ i < 2*m, w i = false) :
    pivot m w = false := by
  rw [pivot_congr (v := fun _ => false) m h]
  unfold pivot oddBits
  rw [B_false]
  rfl

private theorem odd_split (w : Nat → Bool) (i : Nat) :
    B w (2*i+1) = xor (B (evenBits w) i) (B (oddBits w) i) := by
  exact (B_odd w i).trans (congrFun (B_xor (evenBits w) (oddBits w)) i)

private theorem xor_solve (a b c : Bool) : xor a b = c ↔ a = xor b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- The even row follows from the preceding pairs of equations. Writing u,v for
the even and odd positions, u agrees below m with the fixed stream Bv XOR v.
The diagonal bit of B is 1, so the two defects agree at m as well. -/
theorem fixed_even_row {m : Nat} {w : Nat → Bool} (hw : BFixed (2*m) w) :
    B w (2*m) = w (2*m) := by
  let u := evenBits w
  let v := oddBits w
  let z := fun i => xor (B v i) (v i)
  have hz : B z = z := by
    dsimp only [z]
    rw [B_xor, B_involutive]
    funext i
    cases v i <;> cases B v i <;> rfl
  have hp : ∀ i < m, u i = z i := by
    intro i hi
    have he : B u i = u i := (B_even w i).symm.trans (hw _ (by omega))
    apply (xor_solve (u i) (B v i) (v i)).mp
    rw [← he]
    exact (odd_split w i).symm.trans (hw _ (by omega))
  have hd := B_diag m hp
  rw [hz] at hd
  have eq : B u m = u m := by
    cases hu : B u m <;> cases hu' : u m <;> cases hzm : z m <;> simp_all
  exact (B_even w m).trans eq

theorem fixed_extend_even {m : Nat} {w : Nat → Bool} (hw : BFixed (2*m) w) :
    BFixed (2*m+1) w := by
  intro i hi
  rcases Nat.lt_or_ge i (2*m) with h | h
  · exact hw i h
  · have : i = 2*m := by omega
    exact this ▸ fixed_even_row hw

theorem fixed_extend_odd_iff {m : Nat} {w : Nat → Bool} (hw : BFixed (2*m) w) :
    BFixed (2*m+2) w ↔ w (2*m) = pivot m w := by
  have he : B (evenBits w) m = w (2*m) := (B_even w m).symm.trans (fixed_even_row hw)
  have ho : B w (2*m+1) = w (2*m+1) ↔ w (2*m) = pivot m w := by
    rw [odd_split, he]
    exact xor_solve _ _ _
  constructor
  · intro h
    exact ho.mp (h _ (by omega))
  · intro ht i hi
    rcases Nat.lt_or_ge i (2*m+1) with h | h
    · exact fixed_extend_even hw i h
    · have : i = 2*m+1 := by omega
      exact this ▸ ho.mpr ht

end Layman

end

section

namespace Layman
open OMA.S_oeis_a092434

def TFixed (n : ℕ) (w : ℕ → ℕ) := ∀ i < n, entry w i 0 = w i

def lowBit (v : ℕ) : Bool := decide (v % 2 = 1)

private theorem lowBit_dist (a b : ℕ) :
    lowBit (Nat.dist a b) = xor (lowBit a) (lowBit b) := by
  unfold lowBit Nat.dist
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb] <;> omega

theorem entry_lowBit (w : ℕ → ℕ) (r i : ℕ) :
    lowBit (entry w r i) = bitEntry (fun k => lowBit (w k)) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [entry, bitEntry, lowBit_dist, ih, ih]

theorem entry_local_bound {w : ℕ → ℕ} {m : ℕ} (r i : ℕ)
    (hw : ∀ j, i ≤ j → j ≤ i+r → w j ≤ m) : entry w r i ≤ m := by
  induction r generalizing i with
  | zero => exact hw i (by omega) (by omega)
  | succ r ih =>
    have h1 := ih i (by intro j p q; exact hw j p (by omega))
    have h2 := ih (i+1) (by intro j p q; exact hw j (by omega) (by omega))
    simp only [entry, Nat.dist]
    omega

private theorem entry_next_row (w : ℕ → ℕ) (r i : ℕ) :
    entry (fun j => Nat.dist (w j) (w (j+1))) r i = entry w (r+1) i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp only [entry, ih]

theorem entry_le_one_of_hit {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 2) (r i : ℕ)
    (hit : ∃ j, i ≤ j ∧ j ≤ i+r ∧ w j = 1) : entry w r i ≤ 1 := by
  induction r generalizing w i with
  | zero =>
    obtain ⟨j, p, q, hj⟩ := hit
    have : j = i := by omega
    simp [entry, ← this, hj]
  | succ r ih =>
    let v (j : ℕ) := Nat.dist (w j) (w (j+1))
    have hv (j : ℕ) : v j ≤ 2 := by
      have := hw j
      have := hw (j+1)
      dsimp [v, Nat.dist]
      omega
    rw [← entry_next_row]
    change entry v r i ≤ 1
    by_cases h : ∃ j, i ≤ j ∧ j ≤ i+r ∧ v j = 1
    · exact ih hv i h
    · have const (k : ℕ) (hk : k ≤ r+1) : w (i+k) = 1 ↔ w i = 1 := by
        induction k with
        | zero => simp
        | succ k ihk =>
          have hn : v (i+k) ≠ 1 := by
            intro e
            exact h ⟨i+k, by omega, by omega, e⟩
          have h0 := hw (i+k)
          have h1 := hw (i+k+1)
          dsimp [v, Nat.dist] at hn
          rw [← ihk (by omega)]
          change w (i+k+1) = 1 ↔ w (i+k) = 1
          omega
      obtain ⟨j, hji, hjr, hj⟩ := hit
      have hj' : w (i+(j-i)) = 1 := by simpa [Nat.add_sub_of_le hji] using hj
      have hi : w i = 1 := (const (j-i) (by omega)).mp hj'
      apply entry_local_bound
      intro k hki hkr
      have hk1 := (const (k-i) (by omega)).mpr hi
      have hk2 := (const (k+1-i) (by omega)).mpr hi
      rw [show i+(k-i)=k by omega] at hk1
      rw [show i+(k+1-i)=k+1 by omega] at hk2
      simp [v, hk1, hk2]

private theorem entry_local_double {w v : ℕ → ℕ} (r i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i+r → w j = 2*v j) :
    entry w r i = 2*entry v r i := by
  induction r generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ r ih =>
    rw [entry, entry, ih i (by intro j p q; exact h j p (by omega)),
      ih (i+1) (by intro j p q; exact h j (by omega) (by omega)), Nat.dist_mul_left]

private theorem eq_of_lowBit_eq {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : lowBit a = lowBit b) : a = b := by
  unfold lowBit at h
  by_cases h1 : a % 2 = 1 <;> by_cases h2 : b % 2 = 1 <;> simp_all <;> omega

theorem ternary_fixed_at_iff {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 2) (i : ℕ) :
    entry w i 0 = w i ↔
    B (fun j => lowBit (w j)) i = lowBit (w i) ∧
    ((∀ j ≤ i, w j ≠ 1) → B (fun j => lowBit (w j / 2)) i = lowBit (w i / 2)) ∧
    ((∃ j ≤ i, w j = 1) → w i ≤ 1) := by
  let v (j : ℕ) := w j / 2
  have hdouble (h : ∀ j ≤ i, w j ≠ 1) : entry w i 0 = 2*entry v i 0 := by
    apply entry_local_double
    intro j _ hj
    have hj' := h j (by omega)
    have := hw j
    dsimp [v]
    omega
  have hsmall (h : ∃ j ≤ i, w j = 1) : entry w i 0 ≤ 1 := by
    obtain ⟨j,p,q⟩ := h
    apply entry_le_one_of_hit hw
    exact ⟨j, by omega, by omega, q⟩
  simp only [B, ← entry_lowBit]
  constructor
  · intro he
    refine ⟨congrArg lowBit he, ?_, fun h => he ▸ hsmall h⟩
    intro h
    apply congrArg lowBit
    have hd := hdouble h
    change entry v i 0 = w i / 2
    omega
  · rintro ⟨hp,hq,hs⟩
    by_cases h : ∃ j ≤ i, w j = 1
    · exact eq_of_lowBit_eq (hsmall h) (hs h) hp
    · have hh : ∀ j ≤ i, w j ≠ 1 := by simpa using h
      have hv : entry v i 0 ≤ 1 := by
        apply entry_local_bound
        intro j _ _
        have := hw j
        dsimp [v]
        omega
      have hc := eq_of_lowBit_eq hv (show w i / 2 ≤ 1 by have := hw i; omega) (hq hh)
      have hd := hdouble hh
      have := hh i (by omega)
      have := hw i
      omega

theorem tfixed_iff {n : ℕ} {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 2) :
    TFixed n w ↔
    (∀ i < n, B (fun j => lowBit (w j)) i = lowBit (w i)) ∧
    (∀ i < n, (∀ j ≤ i, w j ≠ 1) → B (fun j => lowBit (w j / 2)) i = lowBit (w i / 2)) ∧
    (∀ i < n, (∃ j ≤ i, w j = 1) → w i ≤ 1) := by
  constructor
  · intro h
    have ht i hi := (ternary_fixed_at_iff hw i).mp (h i hi)
    exact ⟨fun i hi => (ht i hi).1, fun i hi => (ht i hi).2.1, fun i hi => (ht i hi).2.2⟩
  · rintro ⟨hp,hq,hs⟩ i hi
    exact (ternary_fixed_at_iff hw i).mpr ⟨hp i hi, hq i hi, hs i hi⟩

end Layman

end

section

namespace Layman

/-- Admissible pairs after a fixed prefix with no digit one.
`q` is the pivot bit of the halved prefix. -/
def evenPairOK (q : Bool) (p : Fin 3 × Fin 3) : Prop :=
  lowBit p.1.val = false ∧
    ((p.1.val ≠ 1 ∧ p.2.val ≠ 1) → lowBit (p.1.val / 2) = q) ∧
    (p.1.val ≠ 1 ∨ p.2.val ≤ 1)

instance (q : Bool) : DecidablePred (evenPairOK q) := fun p => by
  unfold evenPairOK
  infer_instance

theorem evenPairOK_count (q : Bool) :
    (Finset.univ.filter (evenPairOK q)).card = 4 := by
  cases q <;> decide

theorem evenPairOK_even_count (q : Bool) :
    (Finset.univ.filter
      (fun p => evenPairOK q p ∧ p.1.val ≠ 1 ∧ p.2.val ≠ 1)).card = 2 := by
  cases q <;> decide

end Layman

end

section

namespace Layman

/-- After a one has occurred, the next pair must be binary. Its first
digit is prescribed by the pivot and its second digit is free. -/
def mixedPairOK (q : Bool) (p : Fin 3 × Fin 3) : Prop :=
  p.1.val ≤ 1 ∧ lowBit p.1.val = q ∧ p.2.val ≤ 1

instance (q : Bool) : DecidablePred (mixedPairOK q) := fun _ => by
  unfold mixedPairOK
  infer_instance

theorem mixedPairOK_count (q : Bool) :
    (Finset.univ.filter (mixedPairOK q)).card = 2 := by
  cases q <;> decide

theorem mixedSingle_count :
    (Finset.univ.filter (fun a : Fin 3 => a.val ≤ 1)).card = 2 := by decide

end Layman

end

section

open OMA.S_oeis_a092434
open Classical
namespace Layman

/-- The prefix has only even digits. -/
def TEven (n : ℕ) (s : ℕ → ℕ) : Prop := ∀ i < n, s i ≠ 1

private abbrev parity (s : ℕ → ℕ) := fun j => lowBit (s j)
private abbrev upperBit (s : ℕ → ℕ) := fun j => lowBit (s j / 2)

private theorem fixed_agree {n : ℕ} {s t : ℕ → ℕ} (hs : TFixed n s)
    (h : ∀ i < n, t i = s i) : TFixed n t := by
  intro i hi
  rw [entry_congr_segment (s := t) (t := s) i 0 (by intro j _ hj; exact h j (by omega))]
  exact (hs i hi).trans (h i hi).symm

private theorem parity_fixed {n : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i ≤ 2) (hs : TFixed n s) :
    BFixed n (parity s) := ((tfixed_iff b).mp hs).1

private theorem upper_fixed {n : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i ≤ 2) (hs : TFixed n s)
    (he : TEven n s) : BFixed n (upperBit s) :=
  fun i hi => ((tfixed_iff b).mp hs).2.1 i hi (fun j hj => he j (by omega))

private theorem even_succ {n : ℕ} {s : ℕ → ℕ} : TEven (n+1) s ↔ TEven n s ∧ s n ≠ 1 := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · rintro ⟨h, h'⟩ i hi
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact h i hlt
    · exact h'

private theorem step_iff {n : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i ≤ 2) :
    TFixed (n+1) s ↔ TFixed n s ∧ B (parity s) n = parity s n ∧
    (TEven (n+1) s → B (upperBit s) n = upperBit s n) ∧
    (TEven n s ∨ s n ≤ 1) := by
  have hp : TFixed (n+1) s ↔ TFixed n s ∧ entry s n 0 = s n := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
    · rintro ⟨h,h'⟩ i hi
      obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact h i hlt
      · exact h'
  rw [hp, ternary_fixed_at_iff b]
  apply and_congr_right
  intro _
  have he : (∀ j ≤ n, s j ≠ 1) ↔ TEven (n+1) s := by
    simp only [TEven, Nat.lt_succ_iff]
  rw [he]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_cases h' : TEven n s
    · exact Or.inl h'
    · unfold TEven at h'
      push Not at h'
      obtain ⟨j,hj,hv⟩ := h'
      exact Or.inr (h ⟨j, Nat.le_of_lt hj, hv⟩)
  · rintro (h|h) ⟨j,hj,hv⟩
    · obtain hlt | rfl := Nat.lt_or_eq_of_le hj
      · exact False.elim (h j hlt hv)
      · omega
    · exact h

private theorem single_rule {m : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i ≤ 2) (h : TFixed (2*m) s) :
    TFixed (2*m+1) s ↔ (TEven (2*m) s ∨ s (2*m) ≤ 1) := by
  rw [step_iff b]
  have hp := fixed_even_row (parity_fixed b h)
  have hh : TEven (2*m+1) s → B (upperBit s) (2*m) = upperBit s (2*m) :=
    fun e => fixed_even_row (upper_fixed b h (even_succ.mp e).1)
  exact ⟨fun a => a.2.2.2, fun a => ⟨h,hp,hh,a⟩⟩

private theorem odd_row_iff {m : ℕ} {w : ℕ → Bool} (h : BFixed (2*m) w) :
    B w (2*m+1) = w (2*m+1) ↔ w (2*m) = pivot m w := by
  rw [← fixed_extend_odd_iff h]
  constructor
  · intro hr i hi
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
    · exact fixed_extend_even h i hlt
    · exact hr
  · exact fun hw => hw _ (by omega)

private theorem pair_rule {m : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i ≤ 2) (h : TFixed (2*m) s) :
    TFixed (2*m+2) s ↔
      (TEven (2*m) s ∨ s (2*m) ≤ 1) ∧
      lowBit (s (2*m)) = pivot m (parity s) ∧
      ((TEven (2*m) s ∧ s (2*m) ≠ 1 ∧ s (2*m+1) ≠ 1) →
          lowBit (s (2*m) / 2) = pivot m (upperBit s)) ∧
      ((TEven (2*m) s ∧ s (2*m) ≠ 1) ∨ s (2*m+1) ≤ 1) := by
  rw [step_iff b, single_rule b h, odd_row_iff (parity_fixed b h)]
  rw [even_succ (n := 2*m+1), even_succ (n := 2*m)]
  constructor
  · rintro ⟨hs,hp,hh,hd⟩
    refine ⟨hs,hp,?_,hd⟩
    rintro ⟨he,hx,hy⟩
    exact (odd_row_iff (upper_fixed b h he)).mp (hh ⟨⟨he,hx⟩,hy⟩)
  · rintro ⟨hs,hp,hh,hd⟩
    refine ⟨hs,hp,?_,hd⟩
    rintro ⟨⟨he,hx⟩,hy⟩
    exact (odd_row_iff (upper_fixed b h he)).mpr (hh ⟨he,hx,hy⟩)


private theorem update_bound {s : ℕ → ℕ} (b : ∀ i, s i < 3) (n : ℕ) (x : Fin 3) :
    ∀ i, Function.update s n x.val i < 3 := by
  intro i
  by_cases hi : i = n
  · subst i
    simp
  · simpa [Function.update_of_ne hi] using b i

private theorem even_agree {n : ℕ} {s t : ℕ → ℕ} (ha : ∀ i < n, t i = s i) :
    TEven n t ↔ TEven n s := by
  unfold TEven
  constructor
  · intro h i hi
    rw [← ha i hi]
    exact h i hi
  · intro h i hi
    rw [ha i hi]
    exact h i hi

private abbrev paired (m : ℕ) (s : ℕ → ℕ) (p : Fin 3 × Fin 3) :=
  Function.update (Function.update s (2*m) p.1.val) (2*m+1) p.2.val

private theorem paired_agree (m : ℕ) (s : ℕ → ℕ) (p : Fin 3 × Fin 3) {i : ℕ}
    (hi : i < 2*m) : paired m s p i = s i := by
  unfold paired
  rw [Function.update_of_ne (by omega : i ≠ 2*m+1), Function.update_of_ne hi.ne]

private theorem pair_update_rule {m : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i < 3)
    (h : TFixed (2*m) s) (p : Fin 3 × Fin 3) :
    TFixed (2*m+2) (paired m s p) ↔
      (TEven (2*m) s ∨ p.1.val ≤ 1) ∧
      lowBit p.1.val = pivot m (parity s) ∧
      ((TEven (2*m) s ∧ p.1.val ≠ 1 ∧ p.2.val ≠ 1) →
          lowBit (p.1.val / 2) = pivot m (upperBit s)) ∧
      ((TEven (2*m) s ∧ p.1.val ≠ 1) ∨ p.2.val ≤ 1) := by
  let t := paired m s p
  have ha : ∀ i < 2*m, t i = s i := fun _ hi => paired_agree m s p hi
  have bt := update_bound (update_bound b (2*m) p.1) (2*m+1) p.2
  have lo : pivot m (parity t) = pivot m (parity s) :=
    pivot_congr m (fun i hi => congrArg lowBit (ha i hi))
  have up : pivot m (upperBit t) = pivot m (upperBit s) :=
    pivot_congr m (fun i hi => congrArg (fun x => lowBit (x / 2)) (ha i hi))
  have hx : t (2*m) = p.1.val := by
    dsimp only [t, paired]
    rw [Function.update_of_ne (by omega : 2*m ≠ 2*m+1), Function.update_self]
  have hy : t (2*m+1) = p.2.val := Function.update_self _ _ _
  change TFixed (2*m+2) t ↔ _
  rw [pair_rule (s := t) (fun i => Nat.le_of_lt_succ (bt i)) (fixed_agree h ha), even_agree ha,
      lo, up, hx, hy]

private theorem paired_even {m : ℕ} {s : ℕ → ℕ} (p : Fin 3 × Fin 3) :
    TEven (2*m+2) (paired m s p) ↔ TEven (2*m) s ∧ p.1.val ≠ 1 ∧ p.2.val ≠ 1 := by
  rw [even_succ, even_succ, even_agree (fun i hi => paired_agree m s p hi)]
  simp [paired, and_assoc]

private theorem parity_pivot_false {m : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i < 3)
    (e : TEven (2*m) s) : pivot m (parity s) = false := by
  apply pivot_zero_prefix
  intro i hi
  have hb := b i
  have he := e i hi
  obtain h | h : s i = 0 ∨ s i = 2 := by omega
  · simp [parity, h, lowBit]
  · simp [parity, h, lowBit]

private theorem single_update_rule {m : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i < 3)
    (h : TFixed (2*m) s) (a : Fin 3) :
    TFixed (2*m+1) (Function.update s (2*m) a.val) ↔ TEven (2*m) s ∨ a.val ≤ 1 := by
  have ha : ∀ i < 2*m, Function.update s (2*m) a.val i = s i :=
    fun i hi => Function.update_of_ne hi.ne _ _
  rw [single_rule (fun i => Nat.le_of_lt_succ (update_bound b _ a i)) (fixed_agree h ha),
      even_agree ha, Function.update_self]


theorem single_count (m : ℕ) (s : ℕ → ℕ) (bound : ∀ i, s i < 3) (hs : TFixed (2*m) s) :
    (Finset.univ.filter (fun a : Fin 3 =>
      TFixed (2*m+1) (Function.update s (2*m) a.val))).card = if TEven (2*m) s then 3 else 2 := by
  by_cases he : TEven (2*m) s
  · simp only [ite_eq_left he]
    rw [Finset.filter_true_of_mem (fun _ _ => (single_update_rule bound hs _).mpr (Or.inl he))]
    decide
  · simp only [ite_eq_right he]
    rw [Finset.filter_congr (q := fun a : Fin 3 => a.val ≤ 1)
      (fun a _ => by simp [single_update_rule bound hs a, he])]
    exact mixedSingle_count

private theorem pair_even_rule {m : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i < 3)
    (hs : TFixed (2*m) s) (he : TEven (2*m) s) (p : Fin 3 × Fin 3) :
    TFixed (2*m+2) (paired m s p) ↔ evenPairOK (pivot m (upperBit s)) p := by
  simp [pair_update_rule b hs p, evenPairOK, parity_pivot_false b he, he]

private theorem pair_mixed_rule {m : ℕ} {s : ℕ → ℕ} (b : ∀ i, s i < 3)
    (hs : TFixed (2*m) s) (he : ¬ TEven (2*m) s) (p : Fin 3 × Fin 3) :
    TFixed (2*m+2) (paired m s p) ↔ mixedPairOK (pivot m (parity s)) p := by
  simp [pair_update_rule b hs p, mixedPairOK, he]

theorem pair_count (m : ℕ) (s : ℕ → ℕ) (bound : ∀ i, s i < 3) (hs : TFixed (2*m) s) :
    (Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
      TFixed (2*m+2) (Function.update (Function.update s (2*m) p.1.val) (2*m+1) p.2.val))).card =
    if TEven (2*m) s then 4 else 2 := by
  by_cases he : TEven (2*m) s
  · rw [ite_eq_left he, Finset.filter_congr (q := evenPairOK (pivot m (upperBit s)))
        (fun p _ => pair_even_rule bound hs he p)]
    exact evenPairOK_count _
  · rw [ite_eq_right he, Finset.filter_congr (q := mixedPairOK (pivot m (parity s)))
        (fun p _ => pair_mixed_rule bound hs he p)]
    exact mixedPairOK_count _

theorem even_pair_count (m : ℕ) (s : ℕ → ℕ) (bound : ∀ i, s i < 3) (hs : TFixed (2*m) s) :
    (Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
      TFixed (2*m+2) (Function.update (Function.update s (2*m) p.1.val) (2*m+1) p.2.val) ∧
      TEven (2*m+2) (Function.update (Function.update s (2*m) p.1.val) (2*m+1) p.2.val))).card =
    if TEven (2*m) s then 2 else 0 := by
  by_cases he : TEven (2*m) s
  · rw [ite_eq_left he, Finset.filter_congr
        (q := fun p : Fin 3 × Fin 3 => evenPairOK (pivot m (upperBit s)) p ∧
             p.1.val ≠ 1 ∧ p.2.val ≠ 1) (fun p _ => ?_)]
    · exact evenPairOK_even_count _
    · change (TFixed _ (paired m s p) ∧ TEven _ (paired m s p)) ↔ _
      simp [pair_even_rule bound hs he p, paired_even, he]
  · rw [ite_eq_right he, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p _ ⟨_,h⟩
    exact he ((paired_even p).mp h).1

end Layman

end

section

open OMA.S_oeis_a092434
open Classical

namespace Layman

private theorem count_congr_filter {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x) : count P = (Finset.univ.filter Q).card := by
  unfold count
  congr 1
  ext x
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h x

theorem single_count_transfer {n : ℕ} (w : Word n) :
    count (fun x => IsFixed (append w x)) =
      (Finset.univ.filter (fun x : Fin 3 =>
        TFixed (n+1) (Function.update (extend w) n x.val))).card := by
  apply count_congr_filter
  intro x
  rw [← extend_snoc_update]
  exact fixed_iff_stream (append w x)

theorem pair_count_transfer {n : ℕ} (w : Word n) :
    count (fun xy => IsFixed (appendPair w xy)) =
      (Finset.univ.filter (fun xy : Fin 3 × Fin 3 =>
        TFixed (n+2) (Function.update (Function.update (extend w) n xy.1.val)
            (n+1) xy.2.val))).card := by
  apply count_congr_filter
  intro xy
  rw [← extend_appendPair w xy]
  exact fixed_iff_stream (appendPair w xy)

theorem even_pair_count_transfer {n : ℕ} (w : Word n) :
    count (fun xy => IsFixed (appendPair w xy) ∧ AllEven (appendPair w xy)) =
      (Finset.univ.filter (fun xy : Fin 3 × Fin 3 =>
        TFixed (n+2) (Function.update (Function.update (extend w) n xy.1.val) (n+1) xy.2.val) ∧
        TEven (n+2) (Function.update (Function.update (extend w) n xy.1.val) (n+1) xy.2.val))).card := by
  apply count_congr_filter
  intro xy
  rw [← extend_appendPair w xy]
  exact and_congr (fixed_iff_stream _) (even_iff_stream _)

theorem single_fiber {m : ℕ} (w : Word (2*m)) (hw : IsFixed w) :
    count (fun x => IsFixed (append w x)) = if AllEven w then 3 else 2 := by
  rw [single_count_transfer]
  have he : AllEven w ↔ TEven (2*m) (extend w) := even_iff_stream w
  rw [he]
  exact single_count m (extend w) (extend_lt_three w) ((fixed_iff_stream w).mp hw)

theorem pair_fiber {m : ℕ} (w : Word (2*m)) (hw : IsFixed w) :
    count (fun xy => IsFixed (appendPair w xy)) = if AllEven w then 4 else 2 := by
  rw [pair_count_transfer]
  have he : AllEven w ↔ TEven (2*m) (extend w) := even_iff_stream w
  rw [he]
  exact pair_count m (extend w) (extend_lt_three w) ((fixed_iff_stream w).mp hw)

theorem even_pair_fiber {m : ℕ} (w : Word (2*m)) (hw : IsFixed w) :
    count (fun xy => IsFixed (appendPair w xy) ∧ AllEven (appendPair w xy)) =
      if AllEven w then 2 else 0 := by
  rw [even_pair_count_transfer]
  have he : AllEven w ↔ TEven (2*m) (extend w) := even_iff_stream w
  rw [he]
  exact even_pair_count m (extend w) (extend_lt_three w) ((fixed_iff_stream w).mp hw)

end Layman

end

section

namespace Layman

theorem count_formula (C E : ℕ → ℕ) (hc0 : C 0 = 1) (he0 : E 0 = 1)
    (hp : ∀ m, C (2*m+2) = 2*C (2*m) + 2*E (2*m))
    (hs : ∀ m, C (2*m+1) = 2*C (2*m) + E (2*m))
    (he : ∀ m, E (2*m+2) = 2*E (2*m)) :
    ∀ n : ℕ, 1 ≤ n → C n = (n+2)*2^((n-1)/2) := by
  have block : ∀ m : ℕ, C (2*m) = (m+1)*2^m ∧ E (2*m) = 2^m := by
    intro m
    induction m with
    | zero => simpa using And.intro hc0 he0
    | succ m ih =>
      rw [Nat.mul_succ, hp, he, ih.1, ih.2, pow_succ]
      constructor <;> ring
  intro n hn
  let m := n / 2
  have hindex : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
  rcases hindex with h | h
  · have hm : 0 < m := by omega
    have hdiv : (n-1)/2 = m-1 := by omega
    have hpow : (2 : ℕ)^m = 2^(m-1)*2 := by
      conv_lhs => rw [show m = (m-1)+1 by omega]
      exact pow_succ _ _
    rw [hdiv, h, (block m).1, hpow]
    ring
  · have hdiv : (n-1)/2 = m := by omega
    rw [hdiv, h, hs, (block m).1, (block m).2]
    ring

end Layman

end

section

open Layman

theorem OMA.solution : type_of% @OMA.S_oeis_a092434.main := by
  intro n hn
  rw [fixedCount_eq_C]
  apply count_formula C E C_zero E_zero _ _ _ n hn
  · intro m
    exact pair_count_recurrence m fixed_of_snoc (fun w hw => pair_fiber w hw)
  · intro m
    exact one_count_recurrence m fixed_of_snoc (fun w hw => single_fiber w hw)
  · intro m
    exact even_count_recurrence m fixed_of_snoc (fun w hw => even_pair_fiber w hw)

end
