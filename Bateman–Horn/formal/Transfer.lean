import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composite-supported weights and a limit-transfer theorem

The arithmetic weight below is concrete. The limit-transfer theorem has explicit
hypotheses on centred sequences. The number-theoretic verification of these
hypotheses is in the paper, outside this Lean development.
-/

open Filter Topology Finset
noncomputable section
namespace CompositeBH

def pairLog (m a : ℕ) : ℝ :=
  Real.log (a : ℝ) * Real.log ((m / a : ℕ) : ℝ)

def score (m : ℕ) : ℝ :=
  2 * (∑ a ∈ m.divisors, pairLog m a) /
    ((m.divisors.card : ℝ) * Real.log (m : ℝ))

def weight (s : ℝ) (m : ℕ) : ℝ :=
  score m * Real.exp (-s * score m)

lemma pairLog_nonneg {m a : ℕ} (h : a ∈ m.divisors) :
    0 ≤ pairLog m a := by
  have ha : 0 < a := Nat.pos_of_mem_divisors h
  have hm : 0 < m := Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2
  have hb := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors h)) ha
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast ha : 1 ≤ (a : ℝ)))
    (Real.log_nonneg (by exact_mod_cast hb : 1 ≤ ((m / a : ℕ) : ℝ)))

theorem weight_prime (s : ℝ) {m : ℕ} (hp : m.Prime) : weight s m = 0 := by
  have hz : (∑ a ∈ m.divisors, pairLog m a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rcases hp.eq_one_or_self_of_dvd a (Nat.dvd_of_mem_divisors ha) with h|h
    · simp [pairLog, h]
    · simp [pairLog, h, Nat.div_self hp.pos]
  simp [weight, score, hz]

theorem weight_composite (s : ℝ) {m : ℕ} (hm : 2 ≤ m) (h : ¬m.Prime) :
    0 < weight s m := by
  have hm' : 0 < m := by omega
  have he : ∃ a : ℕ, 2 ≤ a ∧ a < m ∧ a ∣ m := by
    by_contra he
    exact h (Nat.prime_def_lt'.mpr ⟨hm, fun a ha hb hc => he ⟨a, ha, hb, hc⟩⟩)
  obtain ⟨a, ha, hlt, hd⟩ := he
  have ham : a ∈ m.divisors := Nat.mem_divisors.mpr ⟨hd, hm'.ne'⟩
  have hb : 1 < m / a := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left a hle
    rw [Nat.mul_div_cancel' hd, Nat.mul_one] at hmul
    exact hlt.not_ge hmul
  have hpa : 1 < a := by omega
  have hx : 0 < pairLog m a := mul_pos
    (Real.log_pos (by exact_mod_cast hpa : 1 < (a : ℝ)))
    (Real.log_pos (by exact_mod_cast hb : 1 < ((m / a : ℕ) : ℝ)))
  have hsum : 0 < ∑ d ∈ m.divisors, pairLog m d :=
    Finset.sum_pos' (fun _ hd' => pairLog_nonneg hd') ⟨a, ham, hx⟩
  have hc : 0 < (m.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨a, ham⟩)
  have hm1 : 1 < m := by omega
  have hl : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm1)
  exact mul_pos (div_pos (mul_pos (by norm_num) hsum) (mul_pos hc hl)) (Real.exp_pos _)

theorem product_pos_iff {r : ℕ} (s : ℝ) (m : Fin r → ℕ) (hm : ∀ i, 2 ≤ m i) :
    0 < ∏ i, weight s (m i) ↔ ∀ i, ¬(m i).Prime := by
  constructor
  · intro h i hi
    have hz : (∏ j, weight s (m j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (weight_prime s hi)
    exact h.ne' hz
  · exact fun h => Finset.prod_pos fun i _ => weight_composite s (hm i) (h i)

open Polynomial in
/-- The zero residue class of q^d f(X/q) evaluates to q^d f(n). -/
theorem lift_eval (f : ℤ[X]) (q n : ℤ) :
    (f.scaleRoots q).eval (q*n) = q^f.natDegree * f.eval n := by
  exact scaleRoots_eval₂_mul (p := f) (RingHom.id ℤ) n q

open Polynomial in
/-- No residue other than zero is a root at the auxiliary prime. -/
theorem lift_root {q : ℤ} (hq : Prime q) (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hl : ¬ q ∣ f.leadingCoeff) (t : ℤ) :
    q ∣ (f.scaleRoots q).eval t ↔ q ∣ t := by
  rw [eval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ]
  have htail : q ∣ ∑ i ∈ Finset.range f.natDegree, (f.scaleRoots q).coeff i * t^i := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [coeff_scaleRoots]
    have hlt := Finset.mem_range.mp hi
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_pow_self q (show f.natDegree - i ≠ 0 by omega)) _) _
  rw [dvd_add_right htail, coeff_scaleRoots_natDegree]
  constructor
  · intro h
    exact (hq.dvd_pow_iff_dvd hd).mp ((hq.dvd_or_dvd h).resolve_left hl)
  · exact fun h => dvd_mul_of_dvd_right ((hq.dvd_pow_iff_dvd hd).mpr h) _

open Polynomial in
theorem lift_nonzero_class {q : ℤ} (hq : Prime q) (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hl : ¬ q ∣ f.leadingCoeff) {c : ℤ} (hc : ¬ q ∣ c) (n : ℤ) :
    ¬ q ∣ (f.scaleRoots q).eval (q*n+c) := by
  rwa [lift_root hq f hd hl, dvd_add_right (dvd_mul_right q n)]

/-- The highest coefficient is recovered from finitely many evaluations. -/
theorem recover {r : ℕ} (x : Fin (r+1) → ℝ) (hx : Function.Injective x)
    (p : Polynomial ℝ) (hp : p.degree < ↑(r+1 : ℕ)) :
    p.coeff r = ∑ i : Fin (r+1), p.eval (x i) /
      ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  have hd : p.degree < ↑(Finset.univ : Finset (Fin (r+1))).card := by simpa using hp
  simpa using Lagrange.coeff_eq_sum (v := x) hx.injOn hd

def Vanishes (a : ℕ → ℝ) : Prop := Tendsto a atTop (𝓝 0)

theorem coeff_limit {r : ℕ} (x : Fin (r+1) → ℝ) (hx : Function.Injective x)
    (p : ℕ → Polynomial ℝ) (hp : ∀ n, (p n).degree < ↑(r+1 : ℕ))
    (he : ∀ i, Vanishes (fun n => (p n).eval (x i))) :
    Vanishes (fun n => (p n).coeff r) := by
  unfold Vanishes at *
  simp_rw [recover x hx _ (hp _)]
  have h := tendsto_finsetSum (f := fun (i : Fin (r+1)) n =>
    (p n).eval (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j))
    Finset.univ (fun i _ => (he i).div_const (∏ j ∈ Finset.univ.erase i, (x i - x j)))
  simpa using h

open Polynomial in
/-- One cofactor vector gives the polynomial ∏(dᵢ X + uᵢ). -/
def row {r : ℕ} (d u : Fin r → ℝ) : ℝ[X] :=
  ∏ i, (C (d i) * X + C (u i))

open Polynomial in
lemma linear_bound (d u : ℝ) : (C d * X + C u).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)

open Polynomial in
theorem row_recovery {r : ℕ} (d u : Fin r → ℝ)
    (x : Fin (r+1) → ℝ) (hx : Function.Injective x) :
    ∏ i, d i = ∑ i : Fin (r+1), (∏ j, (d j * x i + u j)) /
      ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  have hb : (row d u).natDegree ≤ r := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin r, (1 : ℕ) := Finset.sum_le_sum fun i _ => linear_bound (d i) (u i)
      _ = r := by simp
  have hd : (row d u).degree < ↑(r+1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (Nat.lt_succ_of_le hb))
  have hc : (row d u).coeff r = ∏ i, d i := by
    simpa [row, coeff_C_mul_X, coeff_C] using
      (coeff_prod_of_natDegree_le Finset.univ
        (fun i : Fin r => C (d i) * X + C (u i)) 1 (fun _ _ => linear_bound _ _))
  rw [← hc, recover x hx _ hd]
  simp [row, Polynomial.eval_prod]

/-- A centred statistic that is a finite linear combination of cofinal
    reindexings of other centred statistics, up to a term tending to zero.
    Coefficients may vary with n but must have finite limits. -/
def Generated {S : Type*} (F : S → ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ (m : ℕ) (s : Fin m → S) (index : Fin m → ℕ → ℕ)
    (c : Fin m → ℕ → ℝ) (v : Fin m → ℝ),
    (∀ i, Tendsto (index i) atTop atTop) ∧
    (∀ i, Tendsto (c i) atTop (𝓝 (v i))) ∧
    Vanishes (fun n => a n - ∑ i, c i n * F (s i) (index i n))

theorem Generated.vanishes {S : Type*} {F : S → ℕ → ℝ} {a : ℕ → ℝ}
    (h : Generated F a) (hF : ∀ s, Vanishes (F s)) : Vanishes a := by
  obtain ⟨m,s,index,c,v,hi,hc,herr⟩ := h
  unfold Vanishes at *
  have hs : Tendsto (fun n => ∑ i, c i n * F (s i) (index i n)) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (f := fun (i : Fin m) n => c i n * F (s i) (index i n))
      Finset.univ (fun i _ => (hc i).mul ((hF (s i)).comp (hi i)))
    simpa [Function.comp_def] using ht
  simpa using herr.add hs

/-- Forward interface. Use the centred fibre contribution up to K ≤ X^(1/8),
    zero above it; the weighted tail and the replacement error belong to the
    final vanishing remainder. -/
def FromFibres {S : Type*} (P : S → ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ (term : ℕ → ℕ → ℝ) (bound : ℕ → ℝ),
    Summable bound ∧
    (∀ᶠ n in atTop, ∀ k, ‖term n k‖ ≤ bound k) ∧
    (∀ k, Generated P (fun n => term n k)) ∧
    Vanishes (fun n => a n - ∑' k, term n k)

theorem FromFibres.vanishes {S : Type*} {P : S → ℕ → ℝ} {a : ℕ → ℝ}
    (h : FromFibres P a) (hp : ∀ s, Vanishes (P s)) : Vanishes a := by
  obtain ⟨term,bound,hs,hb,hg,he⟩ := h
  have ht := tendsto_tsum_of_dominated_convergence (f := term) (g := fun _ => (0:ℝ))
    hs (fun k => (hg k).vanishes hp) hb
  unfold Vanishes at *
  simpa using he.add ht

/-- The lift polynomials are centred and divided by the product of the degrees. -/
def LiftData {S : Type*} (r : ℕ) (A : S → ℕ → ℝ) (b : ℕ → ℝ) : Prop :=
  ∃ (x : Fin (r+1) → ℝ) (p : ℕ → Polynomial ℝ),
    Function.Injective x ∧
    (∀ n, (p n).degree < ↑(r+1 : ℕ)) ∧
    (∀ i, Generated A (fun n => (p n).eval (x i))) ∧
    (∀ n, (p n).coeff r = b n)

theorem LiftData.vanishes {S : Type*} {r : ℕ} {A : S → ℕ → ℝ} {b : ℕ → ℝ}
    (h : LiftData r A b) (ha : ∀ s, Vanishes (A s)) : Vanishes b := by
  obtain ⟨x,p,hx,hp,he,hc⟩ := h
  have ht := coeff_limit x hx p hp (fun i => (he i).vanishes ha)
  simpa [hc] using ht

/-- Fixed-sieve approximations, with no uniformity in the modulus. -/
def Siftable {S : Type*} (B : S → ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b, Generated B b ∧ ∀ᶠ n in atTop, |a n - b n| < ε

theorem Siftable.vanishes {S : Type*} {B : S → ℕ → ℝ} {a : ℕ → ℝ}
    (h : Siftable B a) (hb : ∀ s, Vanishes (B s)) : Vanishes a := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hg,he⟩ := h (ε/2) (half_pos hε)
  have ht := Metric.tendsto_nhds.mp (hg.vanishes hb) (ε/2) (half_pos hε)
  filter_upwards [he,ht] with n h1 h2
  rw [← Real.dist_eq] at h1
  exact (dist_triangle (a n) (b n) 0).trans_lt
    ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- The analytic implication cycle, under the arithmetic interfaces above.
    There is no assertion here that any one of the limits is known to hold. -/
theorem transfer {S : Type*} {r : ℕ} {P A B : S → ℕ → ℝ}
    (fibres : ∀ s, FromFibres P (A s))
    (lift : ∀ s, LiftData r A (B s))
    (sift : ∀ s, Siftable B (P s)) :
    ((∀ s, Vanishes (P s)) ↔ ∀ s, Vanishes (A s)) ∧
    ((∀ s, Vanishes (A s)) ↔ ∀ s, Vanishes (B s)) := by
  have pa : (∀ s, Vanishes (P s)) → ∀ s, Vanishes (A s) :=
    fun h s => (fibres s).vanishes h
  have ab : (∀ s, Vanishes (A s)) → ∀ s, Vanishes (B s) :=
    fun h s => (lift s).vanishes h
  have bp : (∀ s, Vanishes (B s)) → ∀ s, Vanishes (P s) :=
    fun h s => (sift s).vanishes h
  exact ⟨⟨pa,fun h => bp (ab h)⟩,⟨ab,fun h => pa (bp h)⟩⟩

/-- Scalar arithmetic in the geometric estimate, after dividing by log₂ N. -/
theorem spectral_threshold (t b : ℝ)
    (h : (1 - t) * (3 / 8 : ℝ) ≤ 3 * t + b) :
    1 / 9 - (8 / 27) * b ≤ t := by
  linarith


/-- Finite residue subtraction at the level of arbitrary real branch sums.
    There are q+1 classes because q here counts the nonzero classes. -/
theorem isolate_zero (q : ℕ) (f : ℕ → ℝ) :
    (∑ c ∈ range (q+1), f c) - (∑ c ∈ range q, f (c+1)) = f 0 := by
  rw [sum_range_succ']
  ring

/-- A quantitative interpolation bound with a common lower bound on the
    separation of the nodes. Apply to the centred polynomial in Section 8. -/
theorem recover_bound {r : ℕ} (x : Fin (r+1) → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i j, i ≠ j → δ ≤ |x i - x j|)
    (p : Polynomial ℝ) (hp : p.degree < ↑(r+1 : ℕ)) :
    |p.coeff r| ≤ ∑ i, |p.eval (x i)| / δ^r := by
  have hx : Function.Injective x := by
    intro i j he
    by_contra hne
    have h := hgap i j hne
    rw [he, sub_self, abs_zero] at h
    exact (not_lt_of_ge h) hδ
  rw [recover x hx p hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_div, Finset.abs_prod]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ _)
  have hprod : (∏ _j ∈ (univ : Finset (Fin (r+1))).erase i, δ) ≤
      ∏ j ∈ univ.erase i, |x i - x j| :=
    Finset.prod_le_prod₀ (fun _ _ => hδ.le) (fun j hj => hgap i j (mem_erase.mp hj).1.symm)
  simpa using hprod

/-- The right side of (11) can be small on an unbounded set of cutoffs.
    Constants and weights may already be absorbed into tail and err. -/
theorem averaged_zero {d : ℝ} (hd : 0 ≤ d) (tail err : ℕ → ℝ)
    (ht : Tendsto tail atTop (𝓝 0))
    (he : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ z ≥ M, err z < ε)
    (hb : ∀ᶠ z in atTop, d ≤ tail z + err z) : d = 0 := by
  apply le_antisymm _ hd
  by_contra! h
  have ht' : ∀ᶠ z in atTop, tail z < d / 2 :=
    ht.eventually (gt_mem_nhds (by linarith))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hb.and ht')
  obtain ⟨z, hz, hz'⟩ := he (d / 2) (by linarith) M
  obtain ⟨h₁,h₂⟩ := hM z hz
  linarith

end CompositeBH
end
