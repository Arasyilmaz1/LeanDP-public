import Mathlib.Probability.ProbabilityMassFunction.Basic
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.Definitions
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.RandomizedResponseMain
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.BasicLemmas
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.PMFProperties

open SLang
open PMF
open RandomizedResponse
open ENNRealLemmas

-- UNDER CONSTRUCTION --

def coeff_1 (num : Nat) (den : PNat) : NNRat := den / (2 * num)
def coeff_2 (num : Nat) (den : PNat) : NNRat := den / (4 * num) - 1/2

/- Given a list of booleans, p_pushforward returns the total number of "yes" responses
-/
def p_pushforward (l : List Bool) : NNRat :=
  let true_count := (l.filter (fun b => b)).length
  true_count

lemma p_pushforward_rec (hd : Bool) (tl : List Bool):
 p_pushforward (hd :: tl) = p_pushforward [hd] + p_pushforward tl := by
  simp [p_pushforward, List.filter]
  cases hd with
  | true =>
    simp [List.length, Nat.succ_add]
    rw [add_comm]
  | false => simp [List.length, Nat.add_zero]

/- Given a list of users and a query, p_actual returns the total number of "yes" responses
   Our goal is to estimate p_actual. -/
def p_actual {T : Type} (query: T -> Bool) (l : List T) : NNRat :=
  let bool_lst := l.map query
  p_pushforward bool_lst

lemma p_actual_rec {T : Type} (query: T -> Bool) (hd : T) (tl : List T):
  p_actual query (hd :: tl) = p_actual query [hd] + p_actual query tl := by
  simp [p_actual, List.map]
  rw [p_pushforward_rec]

/- Unbiased estimator. -/
def p_estimate {T : Type} (query: T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) : SLang NNRat := do
  let randomized ← RRSample query num den h l
  let avg_yes := p_pushforward randomized -- this is like 1/n ∑ Y_i in the paper
  /- now "return avg_yes" would gives a function that, for each NNRat q,
     returns the probability that the proportion of "yes" responses
     after doing randomized response on l is equal to q. What we return is just
     this but recentered and rescaled appropriately. -/
  return (coeff_1 num den) * avg_yes - (coeff_2 num den)

/- Not sure if we need this, this just rewrites the RR definition -/
lemma RRSample_diff_lengths_simp {T : Type} (query: T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
  RRSample query num den h l a = (if l.length = a.length then RRSample query num den h l a else 0) := by
  split
  next h_1 => simp
  next h_1 =>
    rw [RRSample_diff_lengths]
    simp
    exact h_1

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
    ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward b - coeff_2 num den)) else 0) =
  (if b.head? = some (query hd) then
  RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail *
    ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [query hd] + p_pushforward b.tail) - coeff_2 num den)) else 0) := by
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
    ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward b - coeff_2 num den)) else 0) =
  (if b.head? = some (!(query hd)) then
  RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl b.tail *
    ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward b.tail) - coeff_2 num den)) else 0) := by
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

/- Proof of main lemma is complete assuming this helper. -/
lemma estimator_unbiased_helper {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
 (∑' (b : List Bool),
    RRSample query num den h l b * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward b - coeff_2 num den))) =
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
    set f := fun (b : List Bool) => RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b * (ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [query hd] + p_pushforward b) - coeff_2 num den)))
    set g := fun (b : List Bool) => RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl b * (ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward b) - coeff_2 num den)))
    conv =>
       enter [1, 1]
       rw [←list_beta_tsum_only_tl Bool (query hd) f]
    conv =>
       enter [1, 2]
       rw [←list_beta_tsum_only_tl Bool (!(query hd)) g]
    simp [f]
    simp [g]
    have h_plo : ∑' (a : List Bool), RRSingleSample query num den h hd (query hd) * RRSample query num den h tl a * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [query hd] + p_pushforward a) - coeff_2 num den))
    = RRSingleSample query num den h hd (query hd) * ∑' (a : List Bool), RRSample query num den h tl a * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [query hd] + p_pushforward a) - coeff_2 num den)) := by
      rw [← @ENNReal.tsum_mul_left]
      conv =>
        enter [2, 1, i]
        rw [←mul_assoc]
    rw [h_plo]
    have h_plo2 : ∑' (a : List Bool), RRSingleSample query num den h hd (!(query hd)) * RRSample query num den h tl a * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward a) - coeff_2 num den))
    = RRSingleSample query num den h hd (!(query hd)) * ∑' (a : List Bool), RRSample query num den h tl a * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward a) - coeff_2 num den)) := by
      rw [← @ENNReal.tsum_mul_left]
      conv =>
        enter [2, 1, i]
        rw [←mul_assoc]
    rw [h_plo2]
    clear cast f g h_plo h_plo2
    have h1 (a : List Bool): coeff_1 num den * (p_pushforward [query hd] + p_pushforward a) - coeff_2 num den =
      (coeff_1 num den * p_pushforward [query hd]) + (coeff_1 num den * p_pushforward a) - coeff_2 num den := by
       rw [@CanonicallyOrderedCommSemiring.left_distrib]
    have h1b (a : List Bool): ENNReal.ofNNReal ((@NNRat.cast NNReal) ((coeff_1 num den * p_pushforward [query hd]) + (coeff_1 num den * p_pushforward a) - coeff_2 num den)) =
              ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward [query hd])) + ((@NNRat.cast NNReal)  (coeff_1 num den * p_pushforward a - coeff_2 num den)) := by
              norm_cast
              sorry
    conv =>
      enter [1, 1, 2, 1, i]
      rw [h1, h1b]
      rw [@CanonicallyOrderedCommSemiring.left_distrib]
    have h2 (a : List Bool): coeff_1 num den * (p_pushforward [!(query hd)] + p_pushforward a) - coeff_2 num den =
      (coeff_1 num den * p_pushforward [!(query hd)]) + (coeff_1 num den * p_pushforward a) - coeff_2 num den := by
       rw [@CanonicallyOrderedCommSemiring.left_distrib]
    have h2b (a : List Bool): ENNReal.ofNNReal ((@NNRat.cast NNReal) ((coeff_1 num den * p_pushforward [!(query hd)]) + (coeff_1 num den * p_pushforward a) - coeff_2 num den)) =
              ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward [!(query hd)])) + ((@NNRat.cast NNReal)  (coeff_1 num den * p_pushforward a - coeff_2 num den)) := by
              norm_cast
              sorry
    conv =>
      enter [1, 2, 2, 1, i]
      rw [h2, h2b]
      rw [@CanonicallyOrderedCommSemiring.left_distrib]
    conv =>
      enter [1, 1]
      rw [ENNReal.tsum_add]
    conv =>
      enter [1, 2]
      rw [ENNReal.tsum_add]
    simp [ih]
    clear h1 h1b h2 h2b
    /- Now we can use that RRSample normalizes -/
    conv =>
      enter [1, 1, 2, 1]
      rw [@ENNReal.tsum_mul_right]
    conv =>
      enter [1, 2, 2, 1]
      rw [@ENNReal.tsum_mul_right]
    rw [RRSample_norm_CHANGE]
    simp
    cases qt : (query hd) with
    | true =>
      simp [p_pushforward]
     -- rw [RRSingleSample_true_true _ _ _ _ _ qt]
     -- rw [RRSingleSample_true_false _ _ _ _ _ qt]
      have h1: p_actual query [hd] = 1 := by
           simp [p_actual, qt, p_pushforward]
      rw [h1]
      rw [@CanonicallyOrderedCommSemiring.left_distrib]
      rw [add_assoc]
      rw [←@CanonicallyOrderedCommSemiring.right_distrib]
      conv =>
        enter [1, 2, 1]
        rw [add_comm]
        rw [← tsum_bool]
      simp [RRSingleSample_norm_CHANGE]
      have h3: RRSingleSample query num den h hd true * ENNReal.ofNNReal ((@NNRat.cast NNReal)  (coeff_1 num den)) = 1 := by
        rw [RRSingleSample_true_true _ _ _ _ _ qt, coeff_1]
        /- d/2n = 0 ... -/
        sorry
      rw [h3]
    | false =>
      simp [p_pushforward]
      have h1: p_actual query [hd] = 0 := by
           simp [p_actual, qt, p_pushforward]
      simp [h1]
      rw [@CanonicallyOrderedCommSemiring.left_distrib]
      rw [add_comm]
      rw [add_assoc]
      rw [←@CanonicallyOrderedCommSemiring.right_distrib]
      conv =>
        enter [1, 2, 1]
        rw [add_comm]
        rw [ ← tsum_bool]
      simp [RRSingleSample_norm_CHANGE]
      have h3: RRSingleSample query num den h hd true * ENNReal.ofNNReal ((@NNRat.cast NNReal)  (coeff_1 num den)) = 0 := by
        rw [RRSingleSample_false_true _ _ _ _ _ qt, coeff_1]
        sorry
      simp [h3]





    /- Now we need to go the other direction: rewrite p_push_rec back,
       take the terms that don't depend on b outside, etc.
    -/




    sorry

    /- So here's what we need to do.
       First need to split into two sums, one with an ite over b.hd = query hd
       and one with an ite over b.hd ≠ query hd.
       Then use p_pushforward to distribute and simplify until we get something that that looks like
       list_beta_tsum_only_tl. That should get us something that looks like the induction hypothesis.

    -/

/-Expected value formula. Is this what we want? -/
lemma estimator_unbiased {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
  ∑' (q : NNRat), (p_estimate query num den h l q) * (q : NNReal) = (p_actual query l : NNReal) := by
  simp [p_estimate]
  have h1 (q : NNRat): (∑' (a : List Bool), if q = (coeff_1 num den) * p_pushforward a - (coeff_2 num den) then RRSample query num den h l a else 0) * (q : NNReal) =
    (∑' (a : List Bool), if q = (coeff_1 num den) * p_pushforward a - (coeff_2 num den) then RRSample query num den h l a * (q : NNReal) else 0) := by
      rw [← ENNReal.tsum_mul_right]
      aesop
  conv =>
    enter [1, 1, q]
    rw [h1]
  rw [@ENNReal.tsum_comm]
  simp_all [ite_not]
  rw [←estimator_unbiased_helper query num den h l]
