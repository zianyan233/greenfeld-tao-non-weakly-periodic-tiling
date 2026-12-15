module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace CubeNoWeakPeriod

abbrev V := Fin 3 → ℤ

def Band (i : Fin 3) (z : ℤ) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ m % 3 = i.val ∧ m.factorial ≤ z.natAbs ∧
    z.natAbs < (m + 1).factorial

def Paint (i j : Fin 3) (z : ℤ) : Prop :=
  (j = i + 2 ∧ z = 0) ∨ Band i z

def Tube (i : Fin 3) (x : V) : Prop :=
  ∀ j, j ≠ i → Paint i j (x j)

private theorem band_large {i : Fin 3} {z : ℤ} (h : Band i z) : 2 ≤ z.natAbs := by
  obtain ⟨m, hm, _, hlo, _⟩ := h
  exact le_trans (Nat.factorial_le hm) hlo

private theorem band_unique {i k : Fin 3} {z : ℤ} (hi : Band i z) (hk : Band k z) :
    i = k := by
  obtain ⟨m, _, hm, hmlo, hmhi⟩ := hi
  obtain ⟨n, _, hn, hnlo, hnhi⟩ := hk
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact (not_lt_of_ge (le_trans (Nat.factorial_le h) hnlo) hmhi).elim
    · exact h
    · exact (not_lt_of_ge (le_trans (Nat.factorial_le h) hmlo) hnhi).elim
  exact Fin.ext (hm.symm.trans (congrArg (· % 3) hmn |>.trans hn))

private theorem paint_unique {i k j : Fin 3} {z : ℤ}
    (hi : Paint i j z) (hk : Paint k j z) : i = k := by
  rcases hi with ⟨hi, rfl⟩ | hi <;> rcases hk with ⟨hk, hz⟩ | hk
  · have hc : ∀ a b : Fin 3, a + 2 = b + 2 → a = b := by decide
    exact hc i k (hi.symm.trans hk)
  · exfalso; simpa using band_large hk
  · subst z; exfalso; simpa using band_large hi
  · exact band_unique hi hk

theorem tube_unique {i k : Fin 3} {x : V} (hi : Tube i x) (hk : Tube k x) : i = k := by
  have third : ∀ i k : Fin 3, ∃ j : Fin 3, j ≠ i ∧ j ≠ k := by decide
  obtain ⟨j, hji, hjk⟩ := third i k
  exact paint_unique (hi j hji) (hk j hjk)

theorem tube_congr {i : Fin 3} {x y : V} (h : ∀ j, j ≠ i → x j = y j) :
    Tube i x ↔ Tube i y := by
  unfold Tube
  exact forall_congr' (fun j => ⟨fun hx hn => h j hn ▸ hx hn, fun hy hn => (h j hn).symm ▸ hy hn⟩)

private theorem zero_no_tube (i : Fin 3) : ¬ Tube i 0 := by
  have hfin : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 1 ≠ i + 2 := by decide
  intro h
  have ht := h (i + 1) (hfin i).1
  rcases ht with ⟨hj, _⟩ | hb
  · exact (hfin i).2 hj
  · simpa using band_large hb

private theorem band_hit {i : Fin 3} {m : ℕ} {z : ℤ}
    (hm : 2 ≤ m) (hr : m % 3 = i.val) (hz : z ≠ 0) (hb : z.natAbs ≤ m) :
    Band i ((m.factorial : ℤ) * z) := by
  have hpos := Nat.factorial_pos m
  have hh : 1 ≤ z.natAbs := Nat.one_le_iff_ne_zero.mpr (by simpa using hz)
  refine ⟨m, hm, hr, ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    simpa using Nat.mul_le_mul_left m.factorial hh
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.factorial_succ, mul_comm (m+1)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

theorem hits_tube (v : V) (hv : v ≠ 0) : ∃ n : ℤ, ∃ i, Tube i (fun j => n * v j) := by
  have hv' : ∃ j, v j ≠ 0 := by
    by_contra! H
    exact hv (funext H)
  obtain ⟨j, hj⟩ := hv'
  have has_prev : ∀ j : Fin 3, ∃ i, j = i + 1 := by decide
  obtain ⟨i, rfl⟩ := has_prev j
  let m := 3 * (2 + (v 0).natAbs + (v 1).natAbs + (v 2).natAbs) + i.val
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hr : m % 3 = i.val := by dsimp [m]; omega
  refine ⟨m.factorial, i, fun k hk => ?_⟩
  by_cases hvk : v k = 0
  · have fin : ∀ i k : Fin 3, k ≠ i → k ≠ i + 1 → k = i + 2 := by decide
    have hk' : k ≠ i + 1 := fun he => hj (he ▸ hvk)
    exact Or.inl ⟨fin i k hk hk', by simp [hvk]⟩
  · refine Or.inr (band_hit hm hr hvk ?_)
    fin_cases k <;> dsimp [m] <;> omega


noncomputable section

def basis (i : Fin 3) : V := fun j => if j = i then 1 else 0

def shift (x : V) : V := by
  classical
  exact if h : ∃ i, Tube i x then basis (Classical.choose h) else 0

theorem shift_eq {i : Fin 3} {x : V} (h : Tube i x) : shift x = basis i := by
  classical
  have hex : ∃ i, Tube i x := ⟨i, h⟩
  unfold shift
  rw [dite_eq_left hex, tube_unique (Classical.choose_spec hex) h]

theorem shift_zero {x : V} (h : ¬ ∃ i, Tube i x) : shift x = 0 := by
  classical
  unfold shift
  exact dite_eq_right h

def coarse (y : V) : V := fun j => y j / 2

def dbl (x : V) : V := fun j => 2 * x j

def move (y : V) : V := y + shift (coarse y)
def unmove (y : V) : V := y - shift (coarse y)

theorem shift_stable (y z : V) (h : ∀ j, shift (coarse y) j = 0 → z j = y j) :
    shift (coarse z) = shift (coarse y) := by
  by_cases H : ∃ i, Tube i (coarse y)
  · obtain ⟨i, hi⟩ := H
    rw [shift_eq hi]
    have hz : Tube i (coarse z) := (tube_congr (x := coarse y) (y := coarse z)
      (fun j hn => by
        have hx := h j (by rw [shift_eq hi]; simp [basis, hn])
        simp [coarse, hx])).mp hi
    exact shift_eq hz
  · have he := shift_zero H
    have hz : z = y := funext (fun j => h j (by rw [he]; rfl))
    rw [hz]

theorem move_inverse (y : V) : unmove (move y) = y := by
  have h := shift_stable y (move y) (fun j hj => by simp [move, hj])
  unfold unmove
  rw [h]
  simp [move]

theorem unmove_inverse (y : V) : move (unmove y) = y := by
  have h := shift_stable y (unmove y) (fun j hj => by simp [unmove, hj])
  unfold move
  rw [h]
  simp [unmove]

def bitsToInt (b : Fin 3 → Fin 2) : V := fun j => (b j).val

def F : Finset V := by
  classical
  exact (Finset.univ : Finset (Fin 3 → Fin 2)).image bitsToInt

theorem mem_F (f : V) : f ∈ F ↔ ∀ j, f j = 0 ∨ f j = 1 := by
  classical
  rw [F, Finset.mem_image]
  constructor
  · rintro ⟨b, _, rfl⟩ j
    have hj := (b j).isLt
    change (↑(b j).val : ℤ) = 0 ∨ (↑(b j).val : ℤ) = 1
    omega
  · intro h
    refine ⟨fun j => if f j = 0 then 0 else 1, Finset.mem_univ _, ?_⟩
    funext j
    rcases h j with hj | hj <;> simp [bitsToInt, hj]

def anchor (x : V) : V := dbl x + shift x
def A : Set V := Set.range anchor

theorem coarse_add_cube {x f : V} (hf : f ∈ F) : coarse (dbl x + f) = x := by
  funext j
  rcases (mem_F f).mp hf j with h | h <;>
    change (2 * x j + f j) / 2 = x j <;> omega

theorem move_cube {x f : V} (hf : f ∈ F) :
    move (dbl x + f) = anchor x + f := by
  unfold move anchor
  rw [coarse_add_cube hf]
  simp [add_left_comm, add_comm]

def Tiles (tile : Finset V) (origins : Set V) : Prop :=
  ∀ y : V, ∃! p : V × V, p.1 ∈ origins ∧ p.2 ∈ tile ∧ p.1 + p.2 = y

theorem tiles : Tiles F A := by
  intro y
  let u := unmove y
  let x := coarse u
  let f : V := fun j => u j % 2
  have hf : f ∈ F := (mem_F f).mpr (fun j => by dsimp [f]; omega)
  have hs : dbl x + f = u := by
    funext j
    change 2 * (u j / 2) + u j % 2 = u j
    omega
  have hmove : anchor x + f = y :=
    (move_cube hf).symm.trans ((congrArg move hs).trans (unmove_inverse y))
  refine ⟨(anchor x, f), ⟨⟨x, rfl⟩, hf, hmove⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨⟨z, hz⟩, hb, hab⟩
  change anchor z = a at hz
  change b ∈ F at hb
  change a + b = y at hab
  subst a
  have he : dbl z + b = u := by
    have hh : anchor z + b = y := hab
    have hh' := congrArg unmove ((move_cube hb).trans hh)
    rwa [move_inverse] at hh'
  have hx : z = x := (coarse_add_cube hb).symm.trans (congrArg coarse he)
  subst z
  have he' : dbl x + b = dbl x + f := he.trans hs.symm
  exact Prod.ext rfl (add_left_cancel he')

theorem zero_mem : 0 ∈ A := by
  have hz : ¬ ∃ i, Tube i 0 := fun ⟨i, hi⟩ => zero_no_tube i hi
  refine ⟨0, ?_⟩
  rw [anchor, shift_zero hz, add_zero]
  funext j
  simp [dbl]

private theorem coarse_anchor (x : V) : coarse (anchor x) = x := by
  apply coarse_add_cube
  apply (mem_F (shift x)).mpr
  by_cases H : ∃ i, Tube i x
  · obtain ⟨i, hi⟩ := H
    rw [shift_eq hi]
    intro j
    by_cases h : j = i <;> simp [basis, h]
  · rw [shift_zero H]
    intro j
    exact Or.inl rfl

theorem missing_of_tube {x : V} {i : Fin 3} (hx : Tube i x) : dbl x ∉ A := by
  rintro ⟨z, hz⟩
  have hcoarse : coarse (dbl x) = x := by
    funext j
    change (2 * x j) / 2 = x j
    omega
  have he : z = x := (coarse_anchor z).symm.trans ((congrArg coarse hz).trans hcoarse)
  subst z
  rw [anchor, shift_eq hx] at hz
  have hj := congrFun hz i
  simp [basis] at hj

theorem no_line (v : V) (hv : v ≠ 0) : ∃ n : ℤ, n • v ∉ A := by
  obtain ⟨n, i, hi⟩ := hits_tube v hv
  refine ⟨2 * n, ?_⟩
  have h : (2 * n) • v = dbl (fun j => n * v j) := by
    funext j
    change (2 * n) • v j = 2 * (n * v j)
    rw [zsmul_eq_mul]
    exact mul_assoc 2 n (v j)
  rw [h]
  exact missing_of_tube hi

def WeaklyPeriodic (S : Set V) : Prop :=
  ∃ (m : ℕ) (part : Fin m → Set V),
    (∀ k l, k ≠ l → Disjoint (part k) (part l)) ∧
    (⋃ k, part k) = S ∧
    ∀ k, ∃ v : V, v ≠ 0 ∧ ∀ (x : V) (n : ℤ), x ∈ part k → x + n • v ∈ part k

theorem not_weakly_periodic : ¬ WeaklyPeriodic A := by
  rintro ⟨m, part, _, he, hp⟩
  have h0 : 0 ∈ ⋃ k, part k := he.symm ▸ zero_mem
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h0
  obtain ⟨v, hv, hvp⟩ := hp k
  obtain ⟨n, hn⟩ := no_line v hv
  apply hn
  rw [← he]
  exact Set.mem_iUnion.mpr ⟨k, by simpa using hvp 0 n hk⟩

theorem annals_question_10_7 : ∃ tile : Finset V, ∃ origins : Set V,
    Tiles tile origins ∧ ¬ WeaklyPeriodic origins :=
  ⟨F, A, tiles, not_weakly_periodic⟩

end
end CubeNoWeakPeriod
