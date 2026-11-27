import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem 80: Disproof of Polynomial Book-Size Growth Below Edge Density $1/4$

We resolve the main conjecture `Erdos80.erdos_80` negatively (`False ↔ ...`), formalizing an
elementary derandomized tripartite lattice construction based on Jacob Fox and Po-Shen Loh
(*On a problem of Erdős and Rothschild on edges in triangles*, Combinatorica 32 (2012), 619–628,
`arXiv:1106.0290`, incorporating Noga Alon's midpoint observation from Remark 2).

Specifically, at edge density $c = 1/20 \in (0, 1/2)$, for every $r \ge 2$, setting $d = 2 r^4$
and $N = 3 r^d$, we construct a tripartite graph on $N$ vertices such that:
1. Every edge belongs to at least one triangle (`EveryEdgeInTriangle`), via a deterministic greedy
   rounded-midpoint choice in $\{0, \dots, r-1\}^d$.
2. At least $\frac{1}{2} r^{2d} > \frac{1}{20} N^2$ edges are present, proved by an exact finite-sum
   Chebyshev second-moment calculation without probability measure machinery.
3. Every edge belongs to at most $1536^d$ triangles (`bookNumber ≤ 1536^d`), proved via the
   identity $(2c_i - a_i - b_i)^2 = 2(c_i - a_i)^2 + 2(c_i - b_i)^2 - (a_i - b_i)^2$ and an exact
   natural-number generating-sum bound on $\{w \in \mathbb{Z}^d : \sum |w_i| \le 9d\}$.

Choosing $r$ with $r^\varepsilon \ge 1536$ yields $f_{1/20}(N) \le 1536^d \le N^\varepsilon$ for
arbitrarily large $N$, refuting $\forall c \in (0, 1/2), \exists \varepsilon > 0, \forall^\infty n,
n^\varepsilon < f_c(n)$.

*References:*
- [erdosproblems.com/80](https://www.erdosproblems.com/80)
- [FoLo12] J. Fox and P.-S. Loh, *On a problem of Erdős and Rothschild on edges in triangles*,
  Combinatorica 32 (2012), 619–628. [https://arxiv.org/abs/1106.0290](https://arxiv.org/abs/1106.0290)
-/

open Filter Finset SimpleGraph
open scoped Topology

namespace Contribution.Erdos80

/- ## Verbatim Target Definitions (`Erdos80`) -/

open scoped Classical in
/-- The triangles of `G` containing the edge `uv`, matching `SimpleGraph.trianglesContaining`. -/
noncomputable def trianglesContaining {α : Type*} [Fintype α] (G : SimpleGraph α)
    (uv : Sym2 α) : Finset (Finset α) :=
  (G.cliqueFinset 3).filter (fun t ↦ uv.toFinset ⊆ t)

section TargetDefs

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The size of the largest book in `G`, matching `Erdos80.bookNumber`. -/
noncomputable def bookNumber : ℕ :=
  G.edgeFinset.sup fun e => #(trianglesContaining G e)

/-- Every edge of `G` lies in at least one triangle, matching `Erdos80.EveryEdgeInTriangle`. -/
def EveryEdgeInTriangle : Prop :=
  ∀ e ∈ G.edgeFinset, (trianglesContaining G e).Nonempty

/-- Admissible graphs on `Fin n` at density `c`, matching `Erdos80.Admissible`. -/
def Admissible (c : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  c * (n : ℝ) ^ 2 ≤ #G.edgeFinset ∧ EveryEdgeInTriangle G

open Classical in
/-- Minimum book number over all admissible `n`-vertex graphs, matching `Erdos80.f`. -/
noncomputable def f (c : ℝ) (n : ℕ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin n), Admissible c G ∧ bookNumber G = m}

end TargetDefs

/- ## Section 1: Clique, Book-Number, and Graph-Transport Helpers -/

section GraphHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma everyEdgeInTriangle_of_adj (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : ∀ u v : α, G.Adj u v → ∃ w : α, G.Adj u w ∧ G.Adj v w) :
    EveryEdgeInTriangle G := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    obtain ⟨w, huw, hvw⟩ := h u v huv
    refine ⟨{u, v, w}, ?_⟩
    open scoped Classical in
    simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩, ?_⟩
    intro x hx
    simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp

lemma card_trianglesContaining_le (G : SimpleGraph α) [DecidableRel G.Adj]
    {B : ℕ} (hB : ∀ u v : α, G.Adj u v →
      #(Finset.univ.filter fun w : α => G.Adj u w ∧ G.Adj v w) ≤ B) :
    bookNumber G ≤ B := by
  unfold bookNumber
  refine Finset.sup_le fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hsub : trianglesContaining G s(u, v) ⊆
        (Finset.univ.filter fun w : α => G.Adj u w ∧ G.Adj v w).image
          (fun w => ({u, v, w} : Finset α)) := by
      intro t ht
      open scoped Classical in
      simp only [trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht
      obtain ⟨hcl, huv_sub⟩ := ht
      have hu_t : u ∈ t := huv_sub (by simp)
      have hv_t : v ∈ t := huv_sub (by simp)
      have hne : u ≠ v := huv.ne
      have hcard3 : t.card = 3 := hcl.card_eq
      have hpair_sub : ({u, v} : Finset α) ⊆ t := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsdiff_card : (t \ {u, v}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hpair_sub, hcard3, Finset.card_pair hne]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hw_mem : w ∈ t \ {u, v} := hw_eq ▸ Finset.mem_singleton_self w
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
      obtain ⟨hw_t, hwu, hwv⟩ := hw_mem
      have ht_eq : t = {u, v, w} := by
        ext x
        constructor
        · intro hx
          by_cases hxu : x = u
          · simp [hxu]
          · by_cases hxv : x = v
            · simp [hxv]
            · have hx_sdiff : x ∈ t \ {u, v} := by simp [hx, hxu, hxv]
              rw [hw_eq, Finset.mem_singleton] at hx_sdiff
              simp [hx_sdiff]
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      have h3 : G.Adj u v ∧ G.Adj u w ∧ G.Adj v w :=
        SimpleGraph.is3Clique_triple_iff.mp (ht_eq ▸ hcl)
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, h3.2.1, h3.2.2⟩,
        ht_eq.symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hB u v huv))

omit [DecidableEq α] in
lemma card_edgeFinset_comap_equiv {β : Type*} [Fintype β]
    (G : SimpleGraph α) [DecidableRel G.Adj] (e : α ≃ β)
    [DecidableRel (G.comap e.symm).Adj] :
    #(G.comap e.symm).edgeFinset = #G.edgeFinset := by
  refine Finset.card_bij (fun x _ => Sym2.map e.symm x) ?_ ?_ ?_
  · intro x hx
    induction x using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset] at hx ⊢
      exact hx
  · intro x₁ _ x₂ _ h
    exact Sym2.map.injective e.symm.injective h
  · intro y hy
    refine ⟨Sym2.map e y, ?_, ?_⟩
    · induction y using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset] at hy ⊢
        simpa [SimpleGraph.comap_adj] using hy
    · simp [Sym2.map_map]

end GraphHelpers

/- ## Section 2: Tripartite Lattice Graph Definition -/

/-- Lattice points in $\{0, \dots, r - 1\}^d$. -/
abbrev Pt (r d : ℕ) := Fin d → Fin r

/-- Squared Euclidean distance $\sum_{i=0}^{d-1} (u_i - v_i)^2$ on $\{0, \dots, r - 1\}^d$. -/
def sqDist {r d : ℕ} (u v : Pt r d) : ℤ :=
  ∑ i : Fin d, ((u i : ℤ) - (v i : ℤ)) ^ 2

/-- $AB$-distance condition $|6 \|a - b\|_2^2 - (r^2 - 1) d| \le 6 d$. -/
def GoodAB {r d : ℕ} (a b : Pt r d) : Prop :=
  |6 * sqDist a b - ((r : ℤ) ^ 2 - 1) * (d : ℤ)| ≤ 6 * (d : ℤ)

/-- $AC$- and $BC$-distance condition $|24 \|u - c\|_2^2 - (r^2 - 1) d| \le 48 d$. -/
def GoodAC {r d : ℕ} (u c : Pt r d) : Prop :=
  |24 * sqDist u c - ((r : ℤ) ^ 2 - 1) * (d : ℤ)| ≤ 48 * (d : ℤ)

/-- A valid $ABC$ triangle triple in the Fox–Loh pre-construction. -/
def GoodTriple {r d : ℕ} (a b c : Pt r d) : Prop :=
  GoodAB a b ∧ GoodAC a c ∧ GoodAC b c

/-- Raw tripartite adjacency relation on `Fin 3 × Pt r d` formed as the union of all `GoodTriple`
triangles across parts `0`, `1`, and `2`. -/
def foxLohAdj {r d : ℕ} (x y : Fin 3 × Pt r d) : Prop :=
  (x.1 = 0 ∧ y.1 = 1 ∧ ∃ c, GoodTriple x.2 y.2 c) ∨
  (x.1 = 1 ∧ y.1 = 0 ∧ ∃ c, GoodTriple y.2 x.2 c) ∨
  (x.1 = 0 ∧ y.1 = 2 ∧ ∃ b, GoodTriple x.2 b y.2) ∨
  (x.1 = 2 ∧ y.1 = 0 ∧ ∃ b, GoodTriple y.2 b x.2) ∨
  (x.1 = 1 ∧ y.1 = 2 ∧ ∃ a, GoodTriple a x.2 y.2) ∨
  (x.1 = 2 ∧ y.1 = 1 ∧ ∃ a, GoodTriple a y.2 x.2)

/-- The Fox–Loh tripartite graph on `Fin 3 × Pt r d`. -/
def foxLohGraph (r d : ℕ) : SimpleGraph (Fin 3 × Pt r d) where
  Adj := foxLohAdj
  symm := ⟨fun x y h => by
    unfold foxLohAdj at h ⊢
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                  ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))))⟩
  loopless := ⟨fun x h => by
    unfold foxLohAdj at h
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
                  ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
      · rw [h1] at h2; nomatch h2⟩

lemma foxLohGraph_exists_triangle {r d : ℕ} (u v : Fin 3 × Pt r d)
    (h : (foxLohGraph r d).Adj u v) :
    ∃ w : Fin 3 × Pt r d, (foxLohGraph r d).Adj u w ∧ (foxLohGraph r d).Adj v w := by
  rcases h with ⟨hu, hv, c, hT⟩ | ⟨hu, hv, c, hT⟩ | ⟨hu, hv, b, hT⟩ |
                ⟨hu, hv, b, hT⟩ | ⟨hu, hv, a, hT⟩ | ⟨hu, hv, a, hT⟩
  · exact ⟨(2, c), Or.inr (Or.inr (Or.inl ⟨hu, rfl, v.2, hT⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, rfl, u.2, hT⟩))))⟩
  · exact ⟨(2, c), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, rfl, v.2, hT⟩)))),
      Or.inr (Or.inr (Or.inl ⟨hv, rfl, u.2, hT⟩))⟩
  · exact ⟨(1, b), Or.inl ⟨hu, rfl, v.2, hT⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, rfl, u.2, hT⟩))))⟩
  · exact ⟨(1, b), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, rfl, v.2, hT⟩)))),
      Or.inl ⟨hv, rfl, u.2, hT⟩⟩
  · exact ⟨(0, a), Or.inr (Or.inl ⟨hu, rfl, v.2, hT⟩),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, rfl, u.2, hT⟩)))⟩
  · exact ⟨(0, a), Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, rfl, v.2, hT⟩))),
      Or.inr (Or.inl ⟨hv, rfl, u.2, hT⟩)⟩

/- ## Section 3: Deterministic Greedy Midpoint Lemma -/

/-- Sign choice in $\{-1, 0, 1\}$ keeping the running odd-coordinate sum bounded by $r$. -/
def chooseEps (P x : ℤ) : ℤ :=
  if x % 2 = 0 then 0
  else if (0 ≤ P ∧ 0 ≤ x) ∨ (P < 0 ∧ x < 0) then -1
  else 1

/-- Running partial sum $P_k = \sum_{j < k} x_j \varepsilon_j$. -/
def greedySum (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => greedySum x k + x k * chooseEps (greedySum x k) (x k)

lemma abs_step_chooseEps {r P x : ℤ} (hP : |P| ≤ r) (hx : |x| ≤ r) :
    |P + x * chooseEps P x| ≤ r := by
  rw [abs_le] at hP hx ⊢
  unfold chooseEps
  split_ifs with h1 h2
  · simp [hP]
  · have : x * (-1) = -x := by ring
    rw [this]
    rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · simp only [mul_one]
    push Not at h2
    omega

lemma abs_greedySum_le (r : ℤ) (hr : 0 ≤ r) (x : ℕ → ℤ) (hx : ∀ k, |x k| ≤ r) :
    ∀ k : ℕ, |greedySum x k| ≤ r
  | 0 => by simp [greedySum, hr]
  | k + 1 => abs_step_chooseEps (abs_greedySum_le r hr x hx k) (hx k)

lemma sum_range_chooseEps (x : ℕ → ℤ) :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, x j * chooseEps (greedySum x j) (x j)) = greedySum x k
  | 0 => by simp [greedySum]
  | k + 1 => by rw [Finset.sum_range_succ, sum_range_chooseEps x k]; rfl

lemma chooseEps_sq_le_one (P x : ℤ) :
    0 ≤ (chooseEps P x) ^ 2 ∧ (chooseEps P x) ^ 2 ≤ 1 := by
  unfold chooseEps
  split_ifs <;> norm_num

lemma midpoint_coord_valid {r a b P : ℤ} (ha0 : 0 ≤ a) (har : a < r)
    (hb0 : 0 ≤ b) (hbr : b < r) :
    let eps := chooseEps P (b - a)
    (a + b + eps) % 2 = 0 ∧ 0 ≤ (a + b + eps) / 2 ∧ (a + b + eps) / 2 < r := by
  dsimp only
  unfold chooseEps
  split_ifs with h1 h2 <;> omega

/-- Alon's deterministic rounded-midpoint lemma: when $1 \le r \le d$, every `GoodAB a b` pair
extends to an explicit `GoodTriple a b c` in $\{0, \dots, r-1\}^d$. -/
lemma exists_goodTriple_of_goodAB {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    {a b : Pt r d} (hab : GoodAB a b) :
    ∃ c : Pt r d, GoodTriple a b c := by
  let x : ℕ → ℤ := fun k =>
    if hk : k < d then (b ⟨k, hk⟩ : ℤ) - (a ⟨k, hk⟩ : ℤ) else 0
  have hx_le : ∀ k, |x k| ≤ (r : ℤ) := by
    intro k
    dsimp only [x]
    split_ifs with hk
    · rw [abs_le]
      have h1 := (a ⟨k, hk⟩).isLt
      have h2 := (b ⟨k, hk⟩).isLt
      omega
    · simp
  let eps : Fin d → ℤ := fun i => chooseEps (greedySum x i.1) (x i.1)
  have hcoord : ∀ i : Fin d,
      ((a i : ℤ) + (b i : ℤ) + eps i) % 2 = 0 ∧
      0 ≤ ((a i : ℤ) + (b i : ℤ) + eps i) / 2 ∧
      ((a i : ℤ) + (b i : ℤ) + eps i) / 2 < (r : ℤ) := by
    intro i
    have hxi : x i.1 = (b i : ℤ) - (a i : ℤ) := dif_pos i.isLt
    dsimp only [eps]
    rw [hxi]
    exact midpoint_coord_valid (Nat.cast_nonneg _) (by exact_mod_cast (a i).isLt)
      (Nat.cast_nonneg _) (by exact_mod_cast (b i).isLt)
  let c : Pt r d := fun i =>
    ⟨((a i : ℤ) + (b i : ℤ) + eps i).toNat / 2, by
      have ⟨_, h0, hlt⟩ := hcoord i
      omega⟩
  have hc_val : ∀ i : Fin d, 2 * (c i : ℤ) = (a i : ℤ) + (b i : ℤ) + eps i := by
    intro i
    have ⟨hpar, h0, _⟩ := hcoord i
    have hnat : (c i : ℕ) = ((a i : ℤ) + (b i : ℤ) + eps i).toNat / 2 := rfl
    have hcast : (c i : ℤ) = ↑(((a i : ℤ) + (b i : ℤ) + eps i).toNat / 2) := by
      exact_mod_cast hnat
    rw [hcast]
    omega
  have hsum_eps_sq : 0 ≤ (∑ i : Fin d, (eps i) ^ 2) ∧ (∑ i : Fin d, (eps i) ^ 2) ≤ (d : ℤ) := by
    constructor
    · exact Finset.sum_nonneg fun i _ => (chooseEps_sq_le_one _ _).1
    · calc ∑ i : Fin d, (eps i) ^ 2
          ≤ ∑ _i : Fin d, (1 : ℤ) := Finset.sum_le_sum fun i _ => (chooseEps_sq_le_one _ _).2
        _ = (d : ℤ) := by simp
  have hsum_prod : |∑ i : Fin d, ((b i : ℤ) - (a i : ℤ)) * eps i| ≤ (d : ℤ) := by
    let f_term : ℕ → ℤ := fun k => x k * chooseEps (greedySum x k) (x k)
    have hcongr : (∑ i : Fin d, ((b i : ℤ) - (a i : ℤ)) * eps i) = ∑ i : Fin d, f_term i.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxi : x i.1 = (b i : ℤ) - (a i : ℤ) := dif_pos i.isLt
      dsimp only [eps, f_term]
      rw [hxi]
    have heq : (∑ i : Fin d, ((b i : ℤ) - (a i : ℤ)) * eps i) = greedySum x d := by
      rw [hcongr, Fin.sum_univ_eq_sum_range f_term d, sum_range_chooseEps x d]
    rw [heq]
    exact (abs_greedySum_le (r : ℤ) (by positivity) x hx_le d).trans (by exact_mod_cast hrd)
  have h_ac_id : 4 * sqDist a c =
      sqDist a b + (∑ i : Fin d, (eps i) ^ 2) +
        2 * (∑ i : Fin d, ((b i : ℤ) - (a i : ℤ)) * eps i) := by
    unfold sqDist
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hc_val i
    linear_combination (2 * (c i : ℤ) - 2 * (a i : ℤ) + (b i : ℤ) - (a i : ℤ) + eps i) * hi
  have h_bc_id : 4 * sqDist b c =
      sqDist a b + (∑ i : Fin d, (eps i) ^ 2) -
        2 * (∑ i : Fin d, ((b i : ℤ) - (a i : ℤ)) * eps i) := by
    unfold sqDist
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hc_val i
    linear_combination (2 * (c i : ℤ) - 2 * (b i : ℤ) - (b i : ℤ) + (a i : ℤ) + eps i) * hi
  refine ⟨c, hab, ?_, ?_⟩
  · unfold GoodAC
    unfold GoodAB at hab
    rw [abs_le] at hab hsum_prod ⊢
    constructor <;> linarith [hsum_eps_sq.1, hsum_eps_sq.2]
  · unfold GoodAC
    unfold GoodAB at hab
    rw [abs_le] at hab hsum_prod ⊢
    constructor <;> linarith [hsum_eps_sq.1, hsum_eps_sq.2]

/- ## Section 4: Chebyshev Second-Moment Edge-Count Lower Bound -/

lemma sum_range_int (r : ℕ) :
    2 * (∑ u ∈ Finset.range r, (u : ℤ)) = (r : ℤ) * ((r : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma sum_range_sq_int (r : ℕ) :
    6 * (∑ u ∈ Finset.range r, (u : ℤ) ^ 2) =
      (r : ℤ) * ((r : ℤ) - 1) * (2 * (r : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Exact zero-mean identity $\sum_{u,v < r} (6(u - v)^2 - (r^2 - 1)) = 0$. -/
lemma sum_diff_sq_centered_zero (r : ℕ) :
    (∑ u : Fin r, ∑ v : Fin r, (6 * ((u : ℤ) - (v : ℤ)) ^ 2 - ((r : ℤ) ^ 2 - 1))) = 0 := by
  have h1 := sum_range_int r
  have h2 := sum_range_sq_int r
  have hcast1 : (∑ u : Fin r, (u : ℤ)) = ∑ u ∈ Finset.range r, (u : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun u : ℕ => (u : ℤ)) r
  have hcast2 : (∑ u : Fin r, (u : ℤ) ^ 2) = ∑ u ∈ Finset.range r, (u : ℤ) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun u : ℕ => (u : ℤ) ^ 2) r
  have step : ∀ u : Fin r,
      (∑ v : Fin r, (6 * ((u : ℤ) - (v : ℤ)) ^ 2 - ((r : ℤ) ^ 2 - 1))) =
        (r : ℤ) * (6 * (u : ℤ) ^ 2 - ((r : ℤ) ^ 2 - 1)) -
          6 * (u : ℤ) * (2 * ∑ v : Fin r, (v : ℤ)) +
          6 * (∑ v : Fin r, (v : ℤ) ^ 2) := by
    intro u
    have hexp : ∀ v : Fin r,
        6 * ((u : ℤ) - (v : ℤ)) ^ 2 - ((r : ℤ) ^ 2 - 1) =
          (6 * (u : ℤ) ^ 2 - ((r : ℤ) ^ 2 - 1)) - 12 * (u : ℤ) * (v : ℤ) + 6 * (v : ℤ) ^ 2 := by
      intro v; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  simp_rw [step, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  have sub1 : (∑ x : Fin r, (6 * (x : ℤ) ^ 2 - ((r : ℤ) ^ 2 - 1))) =
      6 * (∑ x : Fin r, (x : ℤ) ^ 2) - (r : ℤ) * ((r : ℤ) ^ 2 - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [sub1, hcast1, hcast2]
  linear_combination (2 * (r : ℤ)) * h2 - 3 * (2 * (∑ u ∈ Finset.range r, (u : ℤ)) +
    (r : ℤ) * ((r : ℤ) - 1)) * h1

/-- Centered single-coordinate variable $X_i(a, b) = 6(a_i - b_i)^2 - (r^2 - 1)$. -/
def coordVar {r d : ℕ} (i : Fin d) (a b : Pt r d) : ℤ :=
  6 * ((a i : ℤ) - (b i : ℤ)) ^ 2 - ((r : ℤ) ^ 2 - 1)

lemma coordVar_sq_le {r d : ℕ} (hr : 1 ≤ r) (i : Fin d) (a b : Pt r d) :
    (coordVar i a b) ^ 2 ≤ 36 * (r : ℤ) ^ 4 := by
  have habs : |coordVar i a b| ≤ 6 * (r : ℤ) ^ 2 := by
    unfold coordVar
    rw [abs_le]
    have hdiff : ((a i : ℤ) - (b i : ℤ)) ^ 2 ≤ ((r : ℤ) - 1) ^ 2 := by
      have ha := (a i).isLt
      have hb := (b i).isLt
      nlinarith
    have hnn : 0 ≤ ((a i : ℤ) - (b i : ℤ)) ^ 2 := sq_nonneg _
    have hrZ : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    constructor <;> nlinarith
  have hsq : |coordVar i a b| ^ 2 ≤ (6 * (r : ℤ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  linarith

/-- Distinct coordinates $i \ne j$ are orthogonal over `Pt r d × Pt r d`. -/
lemma sum_coordVar_mul_eq_zero {r d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (∑ p : Pt r d × Pt r d, coordVar i p.1 p.2 * coordVar j p.1 p.2) = 0 := by
  let Rest := {k : Fin d // k ≠ i} → Fin r
  let S : Pt r d ≃ Fin r × Rest := Equiv.funSplitAt i (Fin r)
  let E : (Pt r d × Pt r d) ≃ ((Fin r × Fin r) × (Rest × Rest)) :=
    (Equiv.prodCongr S S).trans (Equiv.prodProdProdComm (Fin r) Rest (Fin r) Rest)
  rw [← Equiv.sum_comp E.symm]
  have hsimp : ∀ q : (Fin r × Fin r) × (Rest × Rest),
      coordVar i (E.symm q).1 (E.symm q).2 * coordVar j (E.symm q).1 (E.symm q).2 =
        (6 * ((q.1.1 : ℤ) - (q.1.2 : ℤ)) ^ 2 - ((r : ℤ) ^ 2 - 1)) *
          (6 * ((q.2.1 ⟨j, hij.symm⟩ : ℤ) - (q.2.2 ⟨j, hij.symm⟩ : ℤ)) ^ 2 - ((r : ℤ) ^ 2 - 1)) := by
    intro q
    change coordVar i (S.symm (q.1.1, q.2.1)) (S.symm (q.1.2, q.2.2)) *
      coordVar j (S.symm (q.1.1, q.2.1)) (S.symm (q.1.2, q.2.2)) = _
    unfold coordVar
    have ha_i : (S.symm (q.1.1, q.2.1)) i = q.1.1 := by simp [S, Equiv.funSplitAt, Equiv.piSplitAt]
    have hb_i : (S.symm (q.1.2, q.2.2)) i = q.1.2 := by simp [S, Equiv.funSplitAt, Equiv.piSplitAt]
    have ha_j : (S.symm (q.1.1, q.2.1)) j = q.2.1 ⟨j, hij.symm⟩ := by
      simp [S, Equiv.funSplitAt, Equiv.piSplitAt, hij.symm]
    have hb_j : (S.symm (q.1.2, q.2.2)) j = q.2.2 ⟨j, hij.symm⟩ := by
      simp [S, Equiv.funSplitAt, Equiv.piSplitAt, hij.symm]
    rw [ha_i, hb_i, ha_j, hb_j]
  simp_rw [hsimp]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun rest _ => ?_
  dsimp only
  rw [← Finset.sum_mul, Fintype.sum_prod_type, sum_diff_sq_centered_zero r, zero_mul]

/-- Second moment bound $\sum_{a,b} (6 \|a - b\|_2^2 - (r^2 - 1)d)^2 \le 36 d r^4 r^{2d}$. -/
lemma second_moment_bound {r d : ℕ} (hr : 1 ≤ r) :
    (∑ p : Pt r d × Pt r d, (6 * sqDist p.1 p.2 - ((r : ℤ) ^ 2 - 1) * (d : ℤ)) ^ 2) ≤
      36 * (d : ℤ) * (r : ℤ) ^ 4 * (r : ℤ) ^ (2 * d) := by
  have hsum_coord : ∀ a b : Pt r d,
      6 * sqDist a b - ((r : ℤ) ^ 2 - 1) * (d : ℤ) = ∑ i : Fin d, coordVar i a b := by
    intro a b
    unfold sqDist coordVar
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    ring
  simp_rw [hsum_coord, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have swap_inner : ∀ i : Fin d,
      (∑ p : Pt r d × Pt r d, ∑ j : Fin d, coordVar i p.1 p.2 * coordVar j p.1 p.2) =
        ∑ j : Fin d, ∑ p : Pt r d × Pt r d, coordVar i p.1 p.2 * coordVar j p.1 p.2 :=
    fun _ => Finset.sum_comm
  simp_rw [swap_inner]
  have hdiag : ∀ i : Fin d,
      (∑ j : Fin d, ∑ p : Pt r d × Pt r d, coordVar i p.1 p.2 * coordVar j p.1 p.2) =
        ∑ p : Pt r d × Pt r d, (coordVar i p.1 p.2) ^ 2 := by
    intro i
    rw [Fintype.sum_eq_single i]
    · simp_rw [sq]
    · intro j hji
      exact sum_coordVar_mul_eq_zero hji.symm
  simp_rw [hdiag]
  have hcard : (Fintype.card (Pt r d × Pt r d) : ℤ) = (r : ℤ) ^ (2 * d) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [two_mul, pow_add]
  have hi_bound : ∀ i : Fin d,
      (∑ p : Pt r d × Pt r d, (coordVar i p.1 p.2) ^ 2) ≤ 36 * (r : ℤ) ^ 4 * (r : ℤ) ^ (2 * d) := by
    intro i
    calc ∑ p : Pt r d × Pt r d, (coordVar i p.1 p.2) ^ 2
        ≤ ∑ _p : Pt r d × Pt r d, (36 * (r : ℤ) ^ 4) :=
          Finset.sum_le_sum fun p _ => coordVar_sq_le hr i p.1 p.2
      _ = (Fintype.card (Pt r d × Pt r d) : ℤ) * (36 * (r : ℤ) ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 36 * (r : ℤ) ^ 4 * (r : ℤ) ^ (2 * d) := by rw [hcard]; ring
  calc ∑ i : Fin d, ∑ p : Pt r d × Pt r d, (coordVar i p.1 p.2) ^ 2
      ≤ ∑ _i : Fin d, (36 * (r : ℤ) ^ 4 * (r : ℤ) ^ (2 * d)) :=
        Finset.sum_le_sum fun i _ => hi_bound i
    _ = 36 * (d : ℤ) * (r : ℤ) ^ 4 * (r : ℤ) ^ (2 * d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- At $d = 2 r^4$ ($r \ge 1$), at least half of all pairs in `Pt r d × Pt r d` satisfy `GoodAB`,
yielding at least $\frac{1}{2} r^{2d}$ edges in `foxLohGraph r d`. -/
lemma foxLohGraph_card_edges_ge {r : ℕ} (hr : 1 ≤ r)
    [DecidableRel (foxLohGraph r (2 * r ^ 4)).Adj] :
    r ^ (2 * (2 * r ^ 4)) ≤ 2 * #(foxLohGraph r (2 * r ^ 4)).edgeFinset := by
  let d := 2 * r ^ 4
  have hd_def : d = 2 * r ^ 4 := rfl
  have hrd : r ≤ d := by
    have hr4 : r ≤ r ^ 4 := le_self_pow₀ hr (by omega)
    omega
  have hd_pos : 0 < d := by positivity
  let Bad := open scoped Classical in
    (Finset.univ : Finset (Pt r d × Pt r d)).filter fun p => ¬ GoodAB p.1 p.2
  let Good := open scoped Classical in
    (Finset.univ : Finset (Pt r d × Pt r d)).filter fun p => GoodAB p.1 p.2
  have hpart : Good.card + Bad.card = r ^ (2 * d) := by
    have hcard : (Finset.univ : Finset (Pt r d × Pt r d)).card = r ^ (2 * d) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, two_mul, pow_add]
    have hadd := open scoped Classical in Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Pt r d × Pt r d))) (fun p => GoodAB p.1 p.2)
    dsimp only [Good, Bad]
    omega
  have hbad_sq : ∀ p ∈ Bad,
      36 * (d : ℤ) ^ 2 ≤ (6 * sqDist p.1 p.2 - ((r : ℤ) ^ 2 - 1) * (d : ℤ)) ^ 2 := by
    intro p hp
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, GoodAB, not_le] at hp
    have hle : 6 * (d : ℤ) ≤ |6 * sqDist p.1 p.2 - ((r : ℤ) ^ 2 - 1) * (d : ℤ)| := hp.le
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rw [sq_abs] at hsq
    linarith
  have hcheb : (Bad.card : ℤ) * (36 * (d : ℤ) ^ 2) ≤
      36 * (d : ℤ) * (r : ℤ) ^ 4 * (r : ℤ) ^ (2 * d) := by
    calc (Bad.card : ℤ) * (36 * (d : ℤ) ^ 2)
        = ∑ _p ∈ Bad, (36 * (d : ℤ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Bad, (6 * sqDist p.1 p.2 - ((r : ℤ) ^ 2 - 1) * (d : ℤ)) ^ 2 :=
          Finset.sum_le_sum hbad_sq
      _ ≤ ∑ p : Pt r d × Pt r d, (6 * sqDist p.1 p.2 - ((r : ℤ) ^ 2 - 1) * (d : ℤ)) ^ 2 := by
          refine Finset.sum_le_univ_sum_of_nonneg fun p => sq_nonneg _
      _ ≤ 36 * (d : ℤ) * (r : ℤ) ^ 4 * (r : ℤ) ^ (2 * d) := second_moment_bound hr
  have hbad_half : 2 * Bad.card ≤ r ^ (2 * d) := by
    have hdZ : (d : ℤ) = 2 * (r : ℤ) ^ 4 := by exact_mod_cast hd_def
    have hrhs : 36 * (d : ℤ) * (r : ℤ) ^ 4 * (r : ℤ) ^ (2 * d) =
        18 * (d : ℤ) ^ 2 * (r : ℤ) ^ (2 * d) := by rw [hdZ]; ring
    rw [hrhs] at hcheb
    have hd2_pos : (0 : ℤ) < 18 * (d : ℤ) ^ 2 := by positivity
    have h2 : (2 * (Bad.card : ℤ)) * (18 * (d : ℤ) ^ 2) ≤
        (r : ℤ) ^ (2 * d) * (18 * (d : ℤ) ^ 2) := by linarith
    have h3 : 2 * (Bad.card : ℤ) ≤ (r : ℤ) ^ (2 * d) := le_of_mul_le_mul_right h2 hd2_pos
    exact_mod_cast h3
  have hgood_half : r ^ (2 * d) ≤ 2 * Good.card := by omega
  have hinj_edges : Good.card ≤ #(foxLohGraph r d).edgeFinset := by
    let φ : Pt r d × Pt r d → Sym2 (Fin 3 × Pt r d) := fun p => s((0, p.1), (1, p.2))
    have hsub : Good.image φ ⊆ (foxLohGraph r d).edgeFinset := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [SimpleGraph.mem_edgeFinset]
      exact Or.inl ⟨rfl, rfl, exists_goodTriple_of_goodAB hr hrd hp⟩
    have hinj : Set.InjOn φ (Good : Set (Pt r d × Pt r d)) := by
      intro p₁ _ p₂ _ h
      dsimp only [φ] at h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h0, h1⟩ | ⟨h0, _⟩
      · injection h0 with _ hp1
        injection h1 with _ hp2
        exact Prod.ext hp1 hp2
      · injection h0 with h01 _
        nomatch h01
    calc Good.card = (Good.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(foxLohGraph r d).edgeFinset := Finset.card_le_card hsub
  exact hgood_half.trans (Nat.mul_le_mul_left 2 hinj_edges)

/- ## Section 5: Book-Number Upper Bound (`≤ 1536 ^ d`) -/

lemma sum_two_pow_sub_add_two (M : ℕ) :
    (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), 2 ^ (M - k.natAbs)) + 2 = 3 * 2 ^ M := by
  induction M with
  | zero => decide
  | succ m ih =>
    have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ))
          (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((m + 1 : ℕ) : ℤ) ∉
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have ht1 : 2 ^ (m + 1 - (-((m + 1 : ℕ) : ℤ)).natAbs) = 1 := by
      have h : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
      rw [h, Nat.sub_self, pow_zero]
    have ht2 : 2 ^ (m + 1 - (((m + 1 : ℕ) : ℤ)).natAbs) = 1 := by
      have h : (((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
      rw [h, Nat.sub_self, pow_zero]
    rw [ht1, ht2]
    have hmid : (∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), 2 ^ (m + 1 - k.natAbs)) =
        2 * (∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), 2 ^ (m - k.natAbs)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hk_le : k.natAbs ≤ m := by omega
      have hsub : m + 1 - k.natAbs = (m - k.natAbs) + 1 := by omega
      rw [hsub, pow_succ']
    rw [hmid]
    calc 1 + (1 + 2 * ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), 2 ^ (m - k.natAbs)) + 2
        = 2 * ((∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), 2 ^ (m - k.natAbs)) + 2) := by ring
      _ = 2 * (3 * 2 ^ m) := by rw [ih]
      _ = 3 * 2 ^ (m + 1) := by ring

lemma sum_two_pow_sub_le (M : ℕ) :
    (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), 2 ^ (M - k.natAbs)) ≤ 3 * 2 ^ M := by
  have h := sum_two_pow_sub_add_two M
  omega

/-- The set of integer vectors $w \in \mathbb{Z}^d$ with $\sum |w_i| \le 9 d$. -/
noncomputable def goodWFinset (d : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(9 * d : ℤ)) (9 * d : ℤ)).filter
    fun w => (∑ i : Fin d, (w i).natAbs) ≤ 9 * d

/-- Pure natural-number generating-function bound: at most $1536^d$ integer vectors $w \in \mathbb{Z}^d$
satisfy $\sum_{i=0}^{d-1} |w_i| \le 9 d$. -/
lemma card_goodW_le {d : ℕ} (hd : 1 ≤ d) :
    #(goodWFinset d) ≤ 1536 ^ d := by
  let M := 9 * d
  let Box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ)
  let GoodW := Box.filter fun w => (∑ i : Fin d, (w i).natAbs) ≤ M
  change GoodW.card ≤ 1536 ^ d
  have hweight : ∀ w ∈ GoodW, 2 ^ (d * M - M) ≤ ∏ i : Fin d, 2 ^ (M - (w i).natAbs) := by
    intro w hw
    simp only [GoodW, Box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hw
    obtain ⟨hw_box, hw_sum⟩ := hw
    rw [Finset.prod_pow_eq_pow_sum]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hle_M : ∀ i : Fin d, (w i).natAbs ≤ M := fun i => by
      have hi := hw_box i
      omega
    have hsum_sub : (∑ i : Fin d, (M - (w i).natAbs)) + (∑ i : Fin d, (w i).natAbs) = d * M := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin d, M - (w i).natAbs + (w i).natAbs = M := fun i =>
        Nat.sub_add_cancel (hle_M i)
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hprod_sum : (∑ w ∈ Box, ∏ i : Fin d, 2 ^ (M - (w i).natAbs)) ≤ (3 * 2 ^ M) ^ d := by
    have hps := (Finset.prod_univ_sum (ι := Fin d)
      (fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ))
      (fun _ k => 2 ^ (M - k.natAbs))).symm
    dsimp only [Box]
    rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (sum_two_pow_sub_le M) d
  have hexp_eq : (3 * 2 ^ M) ^ d = 1536 ^ d * 2 ^ (d * M - M) := by
    have hdM : M ≤ d * M := Nat.le_mul_of_pos_left M hd
    have hsplit_exp : d * M = M + (d * M - M) := (Nat.add_sub_of_le hdM).symm
    have h1536 : 3 ^ d * 2 ^ M = 1536 ^ d := by
      have hnum : 3 * 2 ^ 9 = 1536 := rfl
      change 3 ^ d * 2 ^ (9 * d) = 1536 ^ d
      rw [pow_mul, ← mul_pow, hnum]
    calc (3 * 2 ^ M) ^ d = 3 ^ d * (2 ^ M) ^ d := mul_pow 3 (2 ^ M) d
      _ = 3 ^ d * 2 ^ (M * d) := by rw [← pow_mul]
      _ = 3 ^ d * 2 ^ (d * M) := by rw [mul_comm M d]
      _ = 3 ^ d * 2 ^ (M + (d * M - M)) := congrArg (fun k => 3 ^ d * 2 ^ k) hsplit_exp
      _ = (3 ^ d * 2 ^ M) * 2 ^ (d * M - M) := by rw [pow_add, ← mul_assoc]
      _ = 1536 ^ d * 2 ^ (d * M - M) := by rw [h1536]
  have hmul : GoodW.card * 2 ^ (d * M - M) ≤ 1536 ^ d * 2 ^ (d * M - M) := by
    calc GoodW.card * 2 ^ (d * M - M)
        = ∑ _w ∈ GoodW, 2 ^ (d * M - M) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ GoodW, ∏ i : Fin d, 2 ^ (M - (w i).natAbs) := Finset.sum_le_sum hweight
      _ ≤ ∑ w ∈ Box, ∏ i : Fin d, 2 ^ (M - (w i).natAbs) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ (3 * 2 ^ M) ^ d := hprod_sum
      _ = 1536 ^ d * 2 ^ (d * M - M) := hexp_eq
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Every `GoodTriple a b c` has $w = 2c - a - b$ satisfying $\sum |w_i| \le 9 d$. -/
lemma goodTriple_natAbs_sum_le {r d : ℕ} {a b c : Pt r d} (h : GoodTriple a b c) :
    (∑ i : Fin d, (2 * (c i : ℤ) - (a i : ℤ) - (b i : ℤ)).natAbs) ≤ 9 * d := by
  obtain ⟨hab, hac, hbc⟩ := h
  unfold GoodAB at hab
  unfold GoodAC at hac hbc
  rw [abs_le] at hab hac hbc
  have hid : 12 * (∑ i : Fin d, (2 * (c i : ℤ) - (a i : ℤ) - (b i : ℤ)) ^ 2) =
      24 * sqDist a c + 24 * sqDist b c - 12 * sqDist a b := by
    unfold sqDist
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsq_le : (∑ i : Fin d, (2 * (c i : ℤ) - (a i : ℤ) - (b i : ℤ)) ^ 2) ≤ 9 * (d : ℤ) := by
    linarith
  have hnat_le_sq : ∀ z : ℤ, (z.natAbs : ℤ) ≤ z ^ 2 := by
    intro z
    have hz : z ^ 2 = (z.natAbs : ℤ) ^ 2 := (Int.natAbs_pow_two z).symm
    rw [hz]
    by_cases h0 : z.natAbs = 0
    · simp [h0]
    · have h1 : (1 : ℤ) ≤ (z.natAbs : ℤ) := by omega
      nlinarith
  have hsum_cast : ((∑ i : Fin d, (2 * (c i : ℤ) - (a i : ℤ) - (b i : ℤ)).natAbs : ℕ) : ℤ) ≤
      9 * (d : ℤ) := by
    rw [Nat.cast_sum]
    exact (Finset.sum_le_sum fun i _ => hnat_le_sq _).trans hsq_le
  exact_mod_cast hsum_cast

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  omega

lemma adj_01_goodAB {r d : ℕ} {a b : Pt r d}
    (h : (foxLohGraph r d).Adj (0, a) (1, b)) : GoodAB a b := by
  rcases h with ⟨_, _, _, hT⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
  · exact hT.1
  · nomatch h1
  · nomatch h2
  · nomatch h1
  · nomatch h1
  · nomatch h1

lemma adj_02_goodAC {r d : ℕ} {a c : Pt r d}
    (h : (foxLohGraph r d).Adj (0, a) (2, c)) : GoodAC a c := by
  rcases h with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, _, hT⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
  · nomatch h2
  · nomatch h1
  · exact hT.2.1
  · nomatch h1
  · nomatch h1
  · nomatch h1

lemma adj_12_goodAC {r d : ℕ} {b c : Pt r d}
    (h : (foxLohGraph r d).Adj (1, b) (2, c)) : GoodAC b c := by
  rcases h with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, _, hT⟩ | ⟨h1, _, _⟩
  · nomatch h1
  · nomatch h2
  · nomatch h1
  · nomatch h1
  · exact hT.2.2
  · nomatch h1

lemma not_adj_same_part {r d : ℕ} (i : Fin 3) (p q : Pt r d) :
    ¬ (foxLohGraph r d).Adj (i, p) (i, q) := by
  intro h
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
                ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
    · dsimp only at h1 h2; rw [h1] at h2; nomatch h2

lemma mem_goodWFinset_of_triple {r d : ℕ} {a b c : Pt r d} (hT : GoodTriple a b c) :
    (fun i => 2 * (c i : ℤ) - (a i : ℤ) - (b i : ℤ)) ∈ goodWFinset d := by
  have hsum := goodTriple_natAbs_sum_le hT
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hsum⟩
  have hi : (2 * (c i : ℤ) - (a i : ℤ) - (b i : ℤ)).natAbs ≤ 9 * d :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum
  rw [Finset.mem_Icc]
  omega

lemma common_neighbors_01_le {r d : ℕ} (hd : 1 ≤ d) [DecidableRel (foxLohGraph r d).Adj]
    (pu pv : Pt r d) (huv : (foxLohGraph r d).Adj (0, pu) (1, pv)) :
    #(Finset.univ.filter fun z : Fin 3 × Pt r d =>
      (foxLohGraph r d).Adj (0, pu) z ∧ (foxLohGraph r d).Adj (1, pv) z) ≤ 1536 ^ d := by
  have hab : GoodAB pu pv := adj_01_goodAB huv
  let φ : Fin 3 × Pt r d → (Fin d → ℤ) := fun z i => 2 * (z.2 i : ℤ) - (pu i : ℤ) - (pv i : ℤ)
  have hle : #(Finset.univ.filter fun z : Fin 3 × Pt r d =>
      (foxLohGraph r d).Adj (0, pu) z ∧ (foxLohGraph r d).Adj (1, pv) z) ≤ #(goodWFinset d) := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨iz, pz⟩ hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases fin3_cases iz with rfl | rfl | rfl
      · exact (not_adj_same_part 0 pu pz hz.1).elim
      · exact (not_adj_same_part 1 pv pz hz.2).elim
      · exact mem_goodWFinset_of_triple ⟨hab, adj_02_goodAC hz.1, adj_12_goodAC hz.2⟩
    · rintro ⟨iz₁, pz₁⟩ hz₁ ⟨iz₂, pz₂⟩ hz₂ hφ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      have h1 : iz₁ = 2 := by
        rcases fin3_cases iz₁ with rfl | rfl | rfl
        · exact (not_adj_same_part 0 pu pz₁ hz₁.1).elim
        · exact (not_adj_same_part 1 pv pz₁ hz₁.2).elim
        · rfl
      have h2 : iz₂ = 2 := by
        rcases fin3_cases iz₂ with rfl | rfl | rfl
        · exact (not_adj_same_part 0 pu pz₂ hz₂.1).elim
        · exact (not_adj_same_part 1 pv pz₂ hz₂.2).elim
        · rfl
      refine Prod.ext (h1.trans h2.symm) (funext fun i => Fin.ext ?_)
      dsimp only
      have hi : 2 * (pz₁ i : ℤ) - (pu i : ℤ) - (pv i : ℤ) =
          2 * (pz₂ i : ℤ) - (pu i : ℤ) - (pv i : ℤ) := congr_fun hφ i
      omega
  exact hle.trans (card_goodW_le hd)

lemma common_neighbors_02_le {r d : ℕ} (hd : 1 ≤ d) [DecidableRel (foxLohGraph r d).Adj]
    (pu pv : Pt r d) (huv : (foxLohGraph r d).Adj (0, pu) (2, pv)) :
    #(Finset.univ.filter fun z : Fin 3 × Pt r d =>
      (foxLohGraph r d).Adj (0, pu) z ∧ (foxLohGraph r d).Adj (2, pv) z) ≤ 1536 ^ d := by
  have hac : GoodAC pu pv := adj_02_goodAC huv
  let φ : Fin 3 × Pt r d → (Fin d → ℤ) := fun z i => 2 * (pv i : ℤ) - (pu i : ℤ) - (z.2 i : ℤ)
  have hle : #(Finset.univ.filter fun z : Fin 3 × Pt r d =>
      (foxLohGraph r d).Adj (0, pu) z ∧ (foxLohGraph r d).Adj (2, pv) z) ≤ #(goodWFinset d) := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨iz, pz⟩ hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases fin3_cases iz with rfl | rfl | rfl
      · exact (not_adj_same_part 0 pu pz hz.1).elim
      · exact mem_goodWFinset_of_triple ⟨adj_01_goodAB hz.1, hac, adj_12_goodAC hz.2.symm⟩
      · exact (not_adj_same_part 2 pv pz hz.2).elim
    · rintro ⟨iz₁, pz₁⟩ hz₁ ⟨iz₂, pz₂⟩ hz₂ hφ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      have h1 : iz₁ = 1 := by
        rcases fin3_cases iz₁ with rfl | rfl | rfl
        · exact (not_adj_same_part 0 pu pz₁ hz₁.1).elim
        · rfl
        · exact (not_adj_same_part 2 pv pz₁ hz₁.2).elim
      have h2 : iz₂ = 1 := by
        rcases fin3_cases iz₂ with rfl | rfl | rfl
        · exact (not_adj_same_part 0 pu pz₂ hz₂.1).elim
        · rfl
        · exact (not_adj_same_part 2 pv pz₂ hz₂.2).elim
      refine Prod.ext (h1.trans h2.symm) (funext fun i => Fin.ext ?_)
      dsimp only
      have hi : 2 * (pv i : ℤ) - (pu i : ℤ) - (pz₁ i : ℤ) =
          2 * (pv i : ℤ) - (pu i : ℤ) - (pz₂ i : ℤ) := congr_fun hφ i
      omega
  exact hle.trans (card_goodW_le hd)

lemma common_neighbors_12_le {r d : ℕ} (hd : 1 ≤ d) [DecidableRel (foxLohGraph r d).Adj]
    (pu pv : Pt r d) (huv : (foxLohGraph r d).Adj (1, pu) (2, pv)) :
    #(Finset.univ.filter fun z : Fin 3 × Pt r d =>
      (foxLohGraph r d).Adj (1, pu) z ∧ (foxLohGraph r d).Adj (2, pv) z) ≤ 1536 ^ d := by
  have hbc : GoodAC pu pv := adj_12_goodAC huv
  let φ : Fin 3 × Pt r d → (Fin d → ℤ) := fun z i => 2 * (pv i : ℤ) - (z.2 i : ℤ) - (pu i : ℤ)
  have hle : #(Finset.univ.filter fun z : Fin 3 × Pt r d =>
      (foxLohGraph r d).Adj (1, pu) z ∧ (foxLohGraph r d).Adj (2, pv) z) ≤ #(goodWFinset d) := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨iz, pz⟩ hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases fin3_cases iz with rfl | rfl | rfl
      · exact mem_goodWFinset_of_triple ⟨adj_01_goodAB hz.1.symm, adj_02_goodAC hz.2.symm, hbc⟩
      · exact (not_adj_same_part 1 pu pz hz.1).elim
      · exact (not_adj_same_part 2 pv pz hz.2).elim
    · rintro ⟨iz₁, pz₁⟩ hz₁ ⟨iz₂, pz₂⟩ hz₂ hφ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      have h1 : iz₁ = 0 := by
        rcases fin3_cases iz₁ with rfl | rfl | rfl
        · rfl
        · exact (not_adj_same_part 1 pu pz₁ hz₁.1).elim
        · exact (not_adj_same_part 2 pv pz₁ hz₁.2).elim
      have h2 : iz₂ = 0 := by
        rcases fin3_cases iz₂ with rfl | rfl | rfl
        · rfl
        · exact (not_adj_same_part 1 pu pz₂ hz₂.1).elim
        · exact (not_adj_same_part 2 pv pz₂ hz₂.2).elim
      refine Prod.ext (h1.trans h2.symm) (funext fun i => Fin.ext ?_)
      dsimp only
      have hi : 2 * (pv i : ℤ) - (pz₁ i : ℤ) - (pu i : ℤ) =
          2 * (pv i : ℤ) - (pz₂ i : ℤ) - (pu i : ℤ) := congr_fun hφ i
      omega
  exact hle.trans (card_goodW_le hd)

/-- Every edge in `foxLohGraph r d` ($d \ge 1$) has at most $1536^d$ common neighbors. -/
lemma foxLohGraph_common_neighbors_le {r d : ℕ} (hd : 1 ≤ d)
    [DecidableRel (foxLohGraph r d).Adj]
    (u v : Fin 3 × Pt r d) (huv : (foxLohGraph r d).Adj u v) :
    #(Finset.univ.filter fun z : Fin 3 × Pt r d =>
      (foxLohGraph r d).Adj u z ∧ (foxLohGraph r d).Adj v z) ≤ 1536 ^ d := by
  have swap_eq : ∀ x y : Fin 3 × Pt r d,
      (Finset.univ.filter fun z : Fin 3 × Pt r d =>
        (foxLohGraph r d).Adj x z ∧ (foxLohGraph r d).Adj y z) =
      (Finset.univ.filter fun z : Fin 3 × Pt r d =>
        (foxLohGraph r d).Adj y z ∧ (foxLohGraph r d).Adj x z) := by
    intro x y
    ext z
    simp [and_comm]
  rcases u with ⟨iu, pu⟩
  rcases v with ⟨iv, pv⟩
  rcases fin3_cases iu with rfl | rfl | rfl <;> rcases fin3_cases iv with rfl | rfl | rfl
  · exact (not_adj_same_part 0 pu pv huv).elim
  · exact common_neighbors_01_le hd pu pv huv
  · exact common_neighbors_02_le hd pu pv huv
  · rw [swap_eq]; exact common_neighbors_01_le hd pv pu huv.symm
  · exact (not_adj_same_part 1 pu pv huv).elim
  · exact common_neighbors_12_le hd pu pv huv
  · rw [swap_eq]; exact common_neighbors_02_le hd pv pu huv.symm
  · rw [swap_eq]; exact common_neighbors_12_le hd pv pu huv.symm
  · exact (not_adj_same_part 2 pu pv huv).elim

/- ## Section 6: Assembling $f_{1/20}(3 r^{2r^4}) \le 1536^{2r^4}$ and Main Theorem -/

lemma f_one_twentieth_le {r : ℕ} (hr : 1 ≤ r) :
    f (1 / 20) (3 * r ^ (2 * r ^ 4)) ≤ 1536 ^ (2 * r ^ 4) := by
  classical
  set d := 2 * r ^ 4 with hd_def
  set N := 3 * r ^ d with hN_def
  have hd : 1 ≤ d := by
    have : 1 ≤ r ^ 4 := one_le_pow₀ hr
    omega
  have hcard : Fintype.card (Fin 3 × Pt r d) = N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let e : Fin 3 × Pt r d ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin N) := (foxLohGraph r d).comap e.symm
  have hadm : Admissible (1 / 20) G := by
    refine ⟨?_, ?_⟩
    · have hed : #G.edgeFinset = #(foxLohGraph r d).edgeFinset :=
        card_edgeFinset_comap_equiv (foxLohGraph r d) e
      have hge := foxLohGraph_card_edges_ge hr
      rw [← hd_def, ← hed] at hge
      have hgeR : ((r : ℝ) ^ (2 * d)) ≤ 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast hge
      have hN2 : (N : ℝ) ^ 2 = 9 * (r : ℝ) ^ (2 * d) := by
        rw [hN_def]
        push_cast
        rw [mul_pow, ← pow_mul, mul_comm d 2]
        ring
      linarith
    · refine everyEdgeInTriangle_of_adj G fun u v huv => ?_
      have huv' : (foxLohGraph r d).Adj (e.symm u) (e.symm v) := huv
      obtain ⟨w, huw, hvw⟩ := foxLohGraph_exists_triangle _ _ huv'
      refine ⟨e w, ?_, ?_⟩
      · simpa [G, SimpleGraph.comap_adj] using huw
      · simpa [G, SimpleGraph.comap_adj] using hvw
  have hbook : bookNumber G ≤ 1536 ^ d := by
    refine card_trianglesContaining_le G fun u v huv => ?_
    have huv' : (foxLohGraph r d).Adj (e.symm u) (e.symm v) := huv
    have hbij : #(Finset.univ.filter fun z : Fin N => G.Adj u z ∧ G.Adj v z) =
        #(Finset.univ.filter fun w : Fin 3 × Pt r d =>
          (foxLohGraph r d).Adj (e.symm u) w ∧ (foxLohGraph r d).Adj (e.symm v) w) := by
      refine Finset.card_bij (fun z _ => e.symm z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz
      · intro z₁ _ z₂ _ h
        exact e.symm.injective h
      · intro w hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa [G, SimpleGraph.comap_adj] using hw
    rw [hbij]
    exact foxLohGraph_common_neighbors_le hd (e.symm u) (e.symm v) huv'
  have hmem : bookNumber G ∈ {m | ∃ H : SimpleGraph (Fin N), Admissible (1 / 20) H ∧ bookNumber H = m} :=
    ⟨G, hadm, rfl⟩
  exact (Nat.sInf_le hmem).trans hbook

/-- Disproof of the polynomial lower-bound statement in Erdős Problem 80 (Fox–Loh 2012). -/
theorem not_erdos_80_poly :
    ¬ ∀ c : ℝ, 0 < c → c < 1 / 2 →
      ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε < f c n := by
  intro hall
  obtain ⟨ε, hε, hev⟩ := hall (1 / 20) (by norm_num) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let r : ℕ := max (max 2 N₀) (⌈(1536 : ℝ) ^ (1 / ε)⌉₊ + 1)
  have hr2 : 2 ≤ r := (le_max_left 2 N₀).trans (le_max_left _ _)
  have hr1 : 1 ≤ r := by omega
  have hN₀_le_r : N₀ ≤ r := (le_max_right 2 N₀).trans (le_max_left _ _)
  have hr_ceil : ⌈(1536 : ℝ) ^ (1 / ε)⌉₊ + 1 ≤ r := le_max_right _ _
  set d := 2 * r ^ 4 with hd_def
  set N := 3 * r ^ d with hN_def
  have hd1 : 1 ≤ d := by
    have : 1 ≤ r ^ 4 := one_le_pow₀ hr1
    omega
  have hN₀_le_N : N₀ ≤ N := by
    have hrd : r ≤ r ^ d := le_self_pow₀ hr1 (by omega)
    omega
  have hlt : (N : ℝ) ^ ε < (f (1 / 20) N : ℝ) := hN₀ N hN₀_le_N
  have hf_le : (f (1 / 20) N : ℝ) ≤ (1536 : ℝ) ^ d := by
    exact_mod_cast f_one_twentieth_le hr1
  have h1536_le_rε : (1536 : ℝ) ≤ (r : ℝ) ^ ε := by
    have hbase : (1536 : ℝ) ^ (1 / ε) ≤ (r : ℝ) := by
      calc (1536 : ℝ) ^ (1 / ε) ≤ (⌈(1536 : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((⌈(1536 : ℝ) ^ (1 / ε)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        _ ≤ (r : ℝ) := by exact_mod_cast hr_ceil
    have hpow := Real.rpow_le_rpow (by positivity) hbase hε.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
    exact hpow
  have h1536d_le_Nε : (1536 : ℝ) ^ d ≤ (N : ℝ) ^ ε := by
    calc (1536 : ℝ) ^ d ≤ ((r : ℝ) ^ ε) ^ d :=
          pow_le_pow_left₀ (by norm_num) h1536_le_rε d
      _ = ((r : ℝ) ^ ε) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
      _ = (r : ℝ) ^ (ε * (d : ℝ)) := (Real.rpow_mul (by positivity) ε (d : ℝ)).symm
      _ = ((r : ℝ) ^ (d : ℝ)) ^ ε := by rw [mul_comm, Real.rpow_mul (by positivity)]
      _ = ((r : ℝ) ^ d) ^ ε := by rw [Real.rpow_natCast]
      _ ≤ (3 * (r : ℝ) ^ d) ^ ε := by
          refine Real.rpow_le_rpow (by positivity) ?_ hε.le
          have : (0 : ℝ) ≤ (r : ℝ) ^ d := by positivity
          linarith
      _ = (N : ℝ) ^ ε := by rw [hN_def]; push_cast; rfl
  linarith

/-- Main theorem `Erdos80.erdos_80` resolved with `False` (verbatim signature from
`FormalConjectures/ErdosProblems/80.lean` at commit `6a786f997e18e8f095762a2830d191b7e25e505e`). -/
theorem erdos_80 :
    False ↔ ∀ c : ℝ, 0 < c → c < 1 / 2 →
      ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε < f c n :=
  iff_of_false id not_erdos_80_poly

/-- Direct disproof matching `¬ (type_of% Erdos80.erdos_80)` under default `True` placeholder. -/
theorem erdos_80_counterexample :
    ¬ (True ↔ ∀ c : ℝ, 0 < c → c < 1 / 2 →
      ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε < f c n) :=
  fun h => not_erdos_80_poly (h.mp trivial)

end Contribution.Erdos80
