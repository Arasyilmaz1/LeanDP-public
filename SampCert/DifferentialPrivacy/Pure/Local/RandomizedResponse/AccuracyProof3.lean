import Mathlib.Probability.ProbabilityMassFunction.Basic
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.Definitions
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.RandomizedResponseMain
import SampCert.DifferentialPrivacy.Pure.Local.RandomizedResponse.BasicLemmas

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

lemma RRSample_diff_lengths_simp_q {T : Type} (query: T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) (k : NNRat):
  RRSample query num den h l a * (k : NNReal) = (if l.length = a.length then RRSample query num den h l a * (k : NNReal) else 0) := by
  sorry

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


lemma RRSample_specify_head (query : T -> Bool) (num : Nat) (den : PNat) (h: 2 * num < den) (hd: T)(tl : List T) (b : List Bool):
  (if assm : b ≠ [] then RRSingleSample query num den h hd (b.head assm) * RRSample query num den h tl b.tail else 0) =
  (if assm : b.head? = some (query hd) then RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail else 0) :=
  by sorry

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
    rw [←ih]
    conv =>
      enter [1, 1, b]
      rw [RRSample_non_empty_helper]
      rw [RRSample_rec_ite_helper]
    conv =>
      enter [1, 1, b]
      rw [RRSample_specify_head]
    have h1: ∑' (b : List Bool), (if assm : b.head? = some (query hd) then RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail else 0) *
      ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward b - coeff_2 num den)) =
      ∑' (b : List Bool), (if assm : b.head? = some (query hd) then RRSingleSample query num den h hd (query hd) * RRSample query num den h tl b.tail * ENNReal.ofNNReal ((@NNRat.cast NNReal) (coeff_1 num den * p_pushforward b - coeff_2 num den)) else 0)
      := by sorry
    rw [h1]
    have h2 (b : List Bool) (assm: b.head? = some (query hd)): b = (b.head (by aesop) :: b.tail) := by simp
    conv =>
      enter [1, 1, b]
      rw (config := {occs := .pos [5]}) [h2 b]
      rw [p_pushforward_rec]
    rw [←list_beta_tsum_only_tl]
    conv =>
      enter [1, 1, b]


      sorry

/-Expected value formula. Is this what we want? -/
lemma estimator_unbiased {T : Type} (query : T -> Bool) (num : Nat) (den : PNat) (h : 2 * num < den) (l : List T) :
  ∑' (q : NNRat), (p_estimate query num den h l q) * (q : NNReal) = (p_actual query l : NNReal) := by
  simp [p_estimate]
  have h1 (q : NNRat): (∑' (a : List Bool), if q = (coeff_1 num den) * p_pushforward a - (coeff_2 num den) then RRSample query num den h l a else 0) * (q : NNReal) =
    (∑' (a : List Bool), if q = (coeff_1 num den) * p_pushforward a - (coeff_2 num den) then RRSample query num den h l a * (q : NNReal) else 0) := by
      sorry
  conv =>
    enter [1, 1, q]
    rw [h1]
  rw [@ENNReal.tsum_comm]
  simp_all [ite_not]
  /- conv =>
    enter [1, 1, b]
    rw [RRSample_diff_lengths_simp_q] -/
  rw [←estimator_unbiased_helper query num den h l]
