import Mathlib.Probability.ProbabilityMassFunction.Basic
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.Definitions
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.RandomizedResponseMain
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.BasicLemmas
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.PMFProperties
import Mathlib.Data.Rat.Cast.CharZero

open SLang
open PMF
open RandomizedResponse
open ENNRealLemmas

/- This is based on lecture notes 3a from Kamath. However,
   we don't try to estimate the average number of "yes" responses
   -- we try to estimate the total (arithmetically it's a bit simpler) -/

/- These are the coefficients for the estimator -/
def coeff_1 (num : Nat) (den : PNat) : NNRat := den / (2 * num)
def c2 (num : Nat) (den : PNat) : NNRat := den / (4 * num) - 1/2
def coeff_2 (n : Nat) (num : Nat) (den : PNat) : NNRat := n * c2 num den

/- For induction proofs with coeff_2-/
lemma coeff_2_rec (n : Nat) (num : Nat) (den : PNat): coeff_2 (n + 1) num den = coeff_2 n num den + coeff_2 1 num den := by
  unfold coeff_2
  rw [@Nat.cast_add]
  rw [right_distrib]

/- Given a list of booleans, p_pushforward returns the total number of "yes" responses -/
def p_pushforward (l : List Bool) : NNRat :=
 (l.filter (fun b => b)).length

/- For induction proofs with p_pushforward-/
lemma p_pushforward_rec (hd : Bool) (tl : List Bool):
 p_pushforward (hd :: tl) = p_pushforward [hd] + p_pushforward tl := by
  simp [p_pushforward, List.filter]
  cases hd with
  | true =>
    simp [List.length, Nat.succ_add]
    rw [add_comm]
  | false => simp [List.length, Nat.add_zero]

/- p_pushforward on a list of length 1-/
lemma p_pushforward_single (b : Bool): p_pushforward [b] = if b then 1 else 0 := by
  cases b with
  | true => simp [p_pushforward]
  | false => simp [p_pushforward]

/- Given a list of users and a query, p_actual returns the total number of "yes" responses
   Our goal is to estimate p_actual. -/
def p_actual {T : Type} (query: T -> Bool) (l : List T) : NNRat :=
  p_pushforward (l.map query)

/- For induction proofs with p_actual-/
lemma p_actual_rec {T : Type} (query: T -> Bool) (hd : T) (tl : List T):
  p_actual query (hd :: tl) = p_actual query [hd] + p_actual query tl := by
  simp [p_actual]
  rw [p_pushforward_rec]

/- p_actual on a list of length 1-/
lemma p_actual_single (query : T -> Bool) (b : T) : p_actual query [b] = if query b then 1 else 0 := by
  rw [p_actual]
  simp [p_pushforward_single]

/- The unbiased estimator. -/
def p_estimate {T : Type} (query: T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) : SLang NNRat := do
  let randomized ← RRSample query num den h l
  let tot_yes := p_pushforward randomized -- this is like ∑ Y_i in the paper
  /- now "return tot_yes" would gives a function that, for each NNRat q,
     returns the probability that the total number of "yes" responses
     after doing randomized response on l is equal to q. What we return is just
     this but recentered and rescaled appropriately. -/
  return (coeff_1 num den) * tot_yes - (coeff_2 l.length num den)

/- Not sure if we need this, this just rewrites the RR definition -/
lemma RRSample_diff_lengths_simp {T : Type} (query: T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
  RRSample query num den h l a = (if l.length = a.length then RRSample query num den h l a else 0) := by
  split
  next h_1 => simp
  next h_1 =>
    rw [RRSample_diff_lengths]
    simp
    exact h_1

/- The next bunch of lemmas are more or less useless mathematically, they just
   make the proof a lot simpler.
-/

lemma empty_iff_len_zero_ite {T : Type} [DecidableEq T] (l : List T):
  (if 0 = l.length then a else b) = (if l = [] then a else b) := by
  rw [@eq_ite_iff]
  cases l with
  | nil => simp
  | cons _ _ => simp [List.length, Nat.succ_ne_zero]

lemma RRSample_rec (query: T -> Bool) (num : Nat) (den : PNat) (h: 2 * num < den) (hd: T)(tl : List T)(b: Bool)(c: List Bool):
RRSample query num den h (hd::tl) (b::c) = RRSingleSample query num den h hd b * RRSample query num den h tl c := by
unfold RRSample
set f := fun x => RRSingleSample query num den h x
rw[mapM_dist_cons f b c hd tl]

lemma RRSample_non_empty_helper (query : T -> Bool) (num : Nat) (den : PNat) (h: 2 * num < den) (b : List Bool):
  RRSample query num den h (hd :: tl) b = if assm: b ≠ [] then RRSample query num den h (hd :: tl) (b.head assm :: b.tail) else 0 := by
  cases b with
  | nil => simp [RRSample, -mapM]
  | cons bhd btl => simp [RRSample, -mapM]

lemma RRSample_rec_ite_helper (query : T -> Bool) (num : Nat) (den : PNat) (h: 2 * num < den) (hd: T)(tl : List T) (b : List Bool):
  (if assm : b ≠ [] then RRSample query num den h (hd :: tl) (b.head assm :: b.tail) else 0) = if assm : b ≠ [] then RRSingleSample query num den h hd (b.head assm) * RRSample query num den h tl b.tail else 0 := by
  cases b with
  | nil => simp
  | cons hd tl => simp [RRSample_rec]

lemma options_test (b : List Bool): True := by
  cases b.head? with
  | none => simp
  | some a => simp

lemma head_none_iff_empty {T : Type} (b : List T):
  b.head? = none ↔ b = [] := by
  cases b with
  | nil => simp
  | cons _ _ => simp [List.head?]

lemma head_some_fwd {T : Type} (b : List T) (a : T) (h: b.head? = some a):
  b.head (by aesop) = a := by
  cases b with
  | nil => simp at h
  | cons _ _ => simp at h; simp [h]

lemma RRSample_specify_head (query : T -> Bool) (num : Nat) (den : PNat) (h: 2 * num < den) (hd: T)(tl : List T) (b : List Bool):
  (if assm : b ≠ [] then RRSingleSample query num den h hd (b.head assm) * RRSample query num den h tl b.tail else 0) =
  (if b.head? = some (query hd) then RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail else
   if b.head? = some (!(query hd)) then RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl b.tail
   else 0) := by
    cases hb: b.head? with
    | none =>
      have h1: b = [] := (head_none_iff_empty b).mp hb
      aesop
    | some val =>
      cases hq: (val == query hd) with
      | true =>
        simp at hq
        rw [hq] at hb
        subst hq
        simp_all only [ne_eq, dite_not, ↓reduceDIte]
        split
        next h_1 =>
          subst h_1
          simp_all only [List.head?_nil]
        next h_1 => have hb2: b.head (by aesop)= query hd := head_some_fwd b _ hb
                    simp [hb2]
      | false =>
        simp at hq
        have hq2: val = ! (query hd) := by rw [← Bool.eq_not_of_ne hq]
        subst hq2
        simp_all only [Bool.not_eq_self, not_false_eq_true, ne_eq, dite_not, Option.some.injEq, ↓reduceDIte]
        split
        next h_1 =>
          subst h_1
          simp_all only [List.head?_nil]
        next h_1 => have hb2: b.head (by aesop) = !(query hd) := head_some_fwd b _ hb
                    simp [hb2]

lemma split_sum {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h: 2 * num < den) (hd : T) (tl : List T) (b : List Bool):
  (if b.head? = some (query hd) then RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail else
   if b.head? = some (!(query hd)) then RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl b.tail
   else 0) =
   (if b.head? = some (query hd) then RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail else 0)
   + (if b.head? = some (!(query hd)) then RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl b.tail
   else 0)
   := by aesop

lemma assoc_rw {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h: 2 * num < den) (hd : T) (tl : List T) (b : List Bool) (c : ENNReal):
  ((if b.head? = some (query hd) then RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail
  else 0) + (if b.head? = some !query hd then
        (RRSingleSample query num den h hd !query hd) * RRSample query num den h tl b.tail
      else 0)) * c =

  ((if b.head? = some (query hd) then RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail * c
  else 0) + (if b.head? = some !query hd then
        (RRSingleSample query num den h hd !query hd) * RRSample query num den h tl b.tail * c
      else 0)) := by aesop

lemma ppf_rw {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h: 2 * num < den) (hd : T) (tl : List T) (b : List Bool):
  (if b.head? = some (query hd) then
  RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail *
    ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward b - coeff_2 (hd :: tl).length num den)) else 0) =
  (if b.head? = some (query hd) then
  RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail *
    ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [query hd] + p_pushforward b.tail) - coeff_2 (hd :: tl).length num den)) else 0) := by
    cases bhd: (b.head? == some (query hd)) with
    | true =>
      simp at bhd
      simp [bhd]
      rw [← head_some_fwd b _ bhd]
      rw [←p_pushforward_rec]
      simp [List.head_cons_tail]
    | false =>
      simp at bhd
      simp [bhd]

lemma ppf_rw2 {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h: 2 * num < den) (hd : T) (tl : List T) (b : List Bool):
  (if b.head? = some (!(query hd)) then
  RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl b.tail *
    ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward b - coeff_2 (hd :: tl).length num den)) else 0) =
  (if b.head? = some (!(query hd)) then
  RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl b.tail *
    ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward b.tail) - coeff_2 (hd :: tl).length num den)) else 0) := by
    cases bhd: (b.head? == some (!(query hd))) with
    | true =>
      simp at bhd
      simp [bhd]
      rw [← head_some_fwd b _ bhd]
      rw [←p_pushforward_rec]
      simp [List.head_cons_tail]
    | false =>
      simp at bhd
      simp [bhd]

/- This should be unified with PMF Properties after we merge branches. -/
lemma RRSample_norm_CHANGE:
∑' (i : List Bool), RRSample query num den h tl i = 1 := by
  rw [← Summable.hasSum_iff ENNReal.summable]
  exact RRSample_PMF_helper query num den h tl

/- This should be unified with PMF Properties after we merge branches. -/
lemma RRSingleSample_norm_CHANGE:
∑' (i : Bool), RRSingleSample query num den h hd i = 1 := by
  rw [← Summable.hasSum_iff ENNReal.summable]
  exact RRSingleSample_PMF_helper query num den h hd

@[simp, norm_cast] lemma NNRat_cast_add {α : Type u_3} [DivisionSemiring α] [CharZero α] (p q : ℚ≥0) : ↑(p + q) = (p + q : α) :=
  NNRat.cast_add_of_ne_zero (Nat.cast_ne_zero.2 p.den_pos.ne') (Nat.cast_ne_zero.2 q.den_pos.ne')

lemma caster (a b : NNRat): (@NNRat.cast NNReal) (a - b) = (@NNRat.cast NNReal) a - (@NNRat.cast NNReal) b := by
  rcases le_total b a with h1
  cases h1 with
   | inl ha =>
    refine eq_tsub_of_add_eq ?inl.h
    rw [←NNRat_cast_add]
    rw [tsub_add_cancel_of_le ha]
   | inr hb => simp_all only [tsub_eq_zero_of_le, NNRat.cast_zero, NNRat.cast_le]

lemma simplifier1: 0 < ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_2 1 num den)) →
  ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_2 1 num den)) < ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward i - coeff_2 tl.length num den)) →
    RRSample query num den h tl i ≠ ⊤ := by
    intro h1 h2
    -- this is easy to prove, just haven't done it yet
    sorry
lemma simplifier2: ∑' (i : List Bool), RRSample query num den h tl i * (ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_2 1 num den))) ≠ ⊤ := by sorry
    -- this is easy to proven, just haven't done it yet


 /- FOR ETHAN: The constraints below are the main issue with our proof. -/
 /- Because ENNReal subtraction is defined as x "-" y := x - (min x y), the statement that
    ∑' f i - ∑' g i = ∑' f i - ∑' g i requires the additional hypothesis that
    f i ≥ g i, ∀i. -/
 theorem ENNReal_tsum_sub_gen {f : α → ENNReal} {g : α → ENNReal} (h₁ : ∑' i, g i ≠ ⊤) (h₂ : g ≤ f) :
    ∑' i, (f i - g i) = ∑' i, f i - ∑' i, g i :=
  have : ∀ i, f i - g i + g i = f i := fun i => tsub_add_cancel_of_le (h₂ i)
  ENNReal.eq_sub_of_add_eq h₁ <| by simp only [← ENNReal.tsum_add, this]

/- FOR ETHAN: This is what we need help proving. -/
/- This is the main lemma that we need to prove. If this is proven, then the proof is complete. -/
lemma estimator_unbiased_helper {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
 (∑' (b : List Bool),
    RRSample query num den h l b * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward b - coeff_2 l.length num den))) =
  (p_actual query l : NNReal) := by
   induction l with
  | nil =>
    simp [RRSample, -mapM, p_actual, p_pushforward]
  | cons hd tl ih =>
    rw [p_actual_rec]
    have cast: ENNReal.ofNNReal ((@NNRat.cast NNReal) (p_actual query [hd] + p_actual query tl)) = (ENNReal.ofNNReal ((@NNRat.cast NNReal) (p_actual query [hd]))) + ENNReal.ofNNReal ((@NNRat.cast NNReal) (p_actual query tl)) := by sorry
    rw [cast]
    conv =>
      enter [1, 1, b]
      rw [RRSample_non_empty_helper]
      rw [RRSample_rec_ite_helper]
    conv =>
      enter [1, 1, b]
      rw [RRSample_specify_head]
      rw [split_sum]
      rw [assoc_rw]
    rw [tsum_add (by simp [ENNReal.summable]) (by simp [ENNReal.summable])]
    conv =>
      enter [1, 1, 1, b]
      rw [ppf_rw]
    conv =>
      enter [1, 2, 1, b]
      rw [ppf_rw2]
    set f := fun (b : List Bool) => RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b * (ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [query hd] + p_pushforward b) - coeff_2 (hd :: tl).length num den)))
    set g := fun (b : List Bool) => RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl b * (ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward b) - coeff_2 (hd :: tl).length num den)))
    conv =>
       enter [1, 1]
       rw [←list_beta_tsum_only_tl Bool (query hd) f]
    conv =>
       enter [1, 2]
       rw [←list_beta_tsum_only_tl Bool (!(query hd)) g]
    simp [f]
    simp [g]
    have h_plo : ∑' (a : List Bool), RRSingleSample query num den h hd (query hd) * RRSample query num den h tl a * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [query hd] + p_pushforward a) - coeff_2 (tl.length + 1) num den))
    = RRSingleSample query num den h hd (query hd) * ∑' (a : List Bool), RRSample query num den h tl a * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [query hd] + p_pushforward a) - coeff_2 (tl.length + 1) num den)) := by
      rw [← @ENNReal.tsum_mul_left]
      conv =>
        enter [2, 1, i]
        rw [←mul_assoc]
    rw [h_plo]
    have h_plo2 : ∑' (a : List Bool), RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl a * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward a) - coeff_2 (tl.length + 1) num den))
    = RRSingleSample query num den h hd (!(query hd)) * ∑' (a : List Bool), RRSample query num den h tl a * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward a) - coeff_2 (tl.length + 1) num den)) := by
      rw [← @ENNReal.tsum_mul_left]
      conv =>
        enter [2, 1, i]
        rw [←mul_assoc]
    rw [h_plo2]
    clear cast f g h_plo h_plo2
    have h1 (a : List Bool): coeff_1 num den * (p_pushforward [query hd] + p_pushforward a) - coeff_2 (tl.length + 1) num den =
      (coeff_1 num den * p_pushforward [query hd]) + (coeff_1 num den * p_pushforward a) - coeff_2 (tl.length + 1) num den := by
       rw [@CanonicallyOrderedCommSemiring.left_distrib]
    conv =>
      enter [1, 1, 2, 1, i]
      rw [h1]
    have h2 (a : List Bool): coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward a) - coeff_2 (tl.length + 1) num den =
      (coeff_1 num den * p_pushforward [!(query hd)]) + (coeff_1 num den * p_pushforward a) - coeff_2 (tl.length + 1) num den := by
       rw [@CanonicallyOrderedCommSemiring.left_distrib]
    set c := ∑' (i : List Bool),
        RRSample query num den h tl i * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den + coeff_1 num den * p_pushforward i - coeff_2 (tl.length + 1) num den))
    -- have h_test: (c : ENNReal) = ENNReal.ofNNReal ((@NNRat.cast NNReal) (p_actual query tl)) := by sorry
    conv =>
       enter [1, 2, 2, 1, i]
       rw [h2]
    clear h1 h2
    cases hq: (query hd) with
    | true =>
      simp [hq, p_pushforward_single, p_actual_single]
      rw [coeff_2_rec]
      have h1 (i : List Bool): ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward i - coeff_2 tl.length num den - coeff_2 1 num den))
          = ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward i - coeff_2 tl.length num den)) - ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_2 1 num den)) := by
          congr
          rw [caster]
      conv =>
        enter [1, 2, 2, 1, i, 2]
        rw [@tsub_add_eq_tsub_tsub]
      conv =>
        enter [1, 2, 2, 1, i]
        rw [h1]
        rw [ENNReal.mul_sub]
        rfl
        apply simplifier1
      --set f := fun (i : List Bool) =>
      -- RRSample query num den h tl i * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward i - coeff_2 tl.length num den))
      conv =>
        enter [1, 2]
        rw [ENNReal_tsum_sub_gen]
        rfl
        apply simplifier2
        -- Unfortunately, this inequality isn't true for all i,
        -- e.g., if I pick i to be the list of length tl.length
        -- where each entry is "false." (LHS is positive, RHS is 0)
    | false =>
      simp [hq, p_pushforward_single, p_actual_single]
      sorry

/-Expected value formula. Is this what we want? -/
lemma estimator_unbiased {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
  ∑' (q : NNRat), (p_estimate query num den h l q) * (q : NNReal) = (p_actual query l : NNReal) := by
  simp [p_estimate]
  have h1 (q : NNRat): (∑' (a : List Bool), if q = (coeff_1 num den) * p_pushforward a - (coeff_2 l.length num den) then RRSample query num den h l a else 0) * (q : NNReal) =
    (∑' (a : List Bool), if q = (coeff_1 num den) * p_pushforward a - (coeff_2 l.length num den) then RRSample query num den h l a * (q : NNReal) else 0) := by
      rw [← ENNReal.tsum_mul_right]
      aesop
  conv =>
    enter [1, 1, q]
    rw [h1]
  rw [@ENNReal.tsum_comm]
  simp_all [ite_not]
  rw [←estimator_unbiased_helper query num den h l]
