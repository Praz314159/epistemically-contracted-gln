import GaussianModel.Foundations.Limit.TensorFactor

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Limit

instance : HasLimits where
  out 𝒰 L _ _ l pos :=
    have := Unbounded.of_le_atTop l
    let ⟨K, w, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 L pos
    ⟨K, w, ⟨Λ, l⟩⟩

namespace Limit
variable {L L' : Lin} [Tensor L] [Degrees L] [World L'] {ι : Type} [Finite ι] {S : Set Site}

instance {L : ℕ → Lin} {c L'} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L'] (Λ : Limit (hyperfilter ℕ) L c L') : Λ.Diagonal :=
  ⟨inferInstance⟩

private theorem exists_termwise (Λ : EquivariantLimit (hyperfilter ℕ) (fun _ => L) (fun _ => 1) L')
    {f : L.Sub ι → L.Sub ι} {r : ℝ} (p : 0 < r) (d : ∀ X Y, dist (f X) (f Y) ≤ dist X Y / r)
    (b : ∀ X, Bdl X → Bdl (f X) ∧ ht (f X) ≤ ht X / r) (Y : L'.Sub ι) : ∃ Z, ∀ {X}, Λ.To X Y → Λ.To (fun n => f (X n)) Z := by
  obtain ⟨X, t⟩ := Λ.exists_to Y
  obtain ⟨S, s, o⟩ := exists_on_family fun n => f (X n)
  refine (Λ.exists_lim_of_on s o fun ε e => ?_).imp fun Z z _ h =>
    z.congr_dist (squeeze_zero (by simp) (fun _ => d ..) (by simpa using (h.dist_zero t).div_const r))
  obtain ⟨C, h⟩ := t.tame _ (mul_pos e p)
  exact ⟨C / r, h.mono fun n ⟨Z, z, l, h⟩ => ⟨_, (b Z z).1, (d ..).trans ((div_le_iff₀ p).2 l), by rw [div_one] at h ⊢; exact (b Z z).2.trans (by gcongr)⟩⟩

private theorem factor_limit (Λ : EquivariantLimit (hyperfilter ℕ) (fun _ => L) (fun _ => 1) L')
    {φ : Ext L L'} (tφ : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ.To (fun _ => X) (φ X))
    {B T : L.Sub Unit} (l : B < T) (c : S.Countable) (f : Factor S B T) :
    Nonempty (Factor S (φ B) (φ T)) := by
  have pos : 0 < rk T - rk B := sub_pos.2 (rk_strictMono l)
  have dist_le {ι : Type} [Finite ι] (X Y : L.Sub ι) : dist (f.down X) (f.down Y) ≤ dist X Y / (rk T - rk B) := by
    have rk_ind {Z : L.Sub ι} (hb : B.pow ι ≤ Z) (ht : Z ≤ T.pow ι) :
        rk (f.down Z) = (rk Z - rk (B.pow ι)) / (rk T - rk B) := by
      rw [f.rk_down, inf_eq_left.2 ht, exc, sup_eq_left.2 hb]
    have exc_le (X Y : L.Sub ι) : exc (f.down X) (f.down Y) = exc (ind B T X) (ind B T Y) / (rk T - rk B) := by
      have lX : ind B T X ≤ T.pow ι := ind_le l.le
      have lY : ind B T Y ≤ T.pow ι := ind_le l.le
      rw [← f.down_induced X, ← f.down_induced Y, sup_comm _ (B.pow ι), sup_comm _ (B.pow ι)]
      change exc (f.down (ind B T X)) (f.down (ind B T Y)) = _
      rw [exc, ← f.down_sup _ lX, rk_ind (le_ind.trans le_sup_left) (sup_le lX lY), rk_ind le_ind lY, ← sub_div, exc]; ring
    rw [dist_eq_excess_add_excess, exc_le X Y, exc_le Y X, ← add_div, ← dist_eq_excess_add_excess]
    exact div_le_div_of_nonneg_right (dist_ind_le X Y) pos.le
  choose θ t using fun ι [Finite ι] => exists_termwise (ι := ι) Λ pos dist_le fun _ => f.ht_down
  choose R r using fun ι [Finite ι] => Λ.exists_to (ι := ι)
  have s {ι : Type} [Finite ι] (Y : L'.Sub ι) := t _ Y (r _ Y)
  have q (Q : L.Sub Unit) {ι : Type} [Finite ι] := (tφ Q).pow ι
  refine ⟨{
    down := ⟨θ _, (t _ ⊤ Λ.to_top).unique (by simpa using Λ.to_top), (t _ ⊥ Λ.to_bot).unique (by simpa using Λ.to_bot), fun {_ _ _ _ g X Y} h => by
      have x := (r _ X).inf ((r _ Y).comap g); rw [inf_eq_left.2 h] at x
      exact (t _ _ x).le ((s Y).comap g) fun n => f.down.le_comap inf_le_right, trivial, trivial⟩
    down_induced X := (t _ _ (((r _ X).inf (q T)).sup (q B))).unique (by simpa only [f.down_induced] using s X)
    down_sup {ι} _ {X} Y h := by
      have x := (r _ X).inf (q T); rw [inf_eq_left.2 h] at x
      exact (t _ _ (x.sup (r _ Y))).unique (((t _ _ x).sup (s Y)).congr (.of_forall fun n => (f.down_sup _ inf_le_right).symm))
    down_comap {ι κ} _ _ g {X} h := by
      have x := (r _ X).sup (q B); rw [sup_eq_left.2 h] at x
      exact (t _ _ (x.comap g)).unique (by simpa only [f.down_comap g le_sup_right] using (t _ _ x).comap g)
    rk_down X := tendsto_nhds_unique (s X).tendsto_rk (by
      simpa only [Lin.Mor.rk_eq, ← f.rk_down] using (((r _ X).inf (q T)).tendsto_excess₂ (q B)).div_const (rk T - rk B))
    ht_down b := by
      obtain ⟨X, x⟩ := Λ.exists_best b
      simpa only [Lin.Mor.rk_eq] using (t _ _ x.lim).ht_le_of_tendsto (.of_forall fun n => by simpa using f.ht_down (x.bdl n)) (x.tendsto_ht.div_const _)
    down_off {ι} _ {X} o := by
      obtain ⟨A, l, a, o⟩ := On.exists_countable o
      obtain ⟨U, -, i, u⟩ := exists_infinite (c.union a)
      obtain ⟨g, x, o⟩ := Λ.exists_move (r _ X) o l (i.mono (by clear * - u; grind))
      exact (t _ _ x).unique (by simpa only [f.down_off (o _)] using x)
    down_perm {ι} _ {g} X h := (t _ _ (Λ.to_perm g (r _ X))).unique (by simpa only [f.down_perm _ h] using Λ.to_perm g (s X)) }⟩

end Limit

theorem exists_factor {L : Lin} [World L] {E' E : L.Sub Unit} (l : E' < E) (n' : Neutral E') (n : Neutral E) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (S : Set Site),
      φ.Conservative ∧ S.Countable ∧ On S (φ E') ∧ On S (φ E) ∧ Nonempty (Factor S (φ E') (φ E)) := by
  obtain ⟨A, a, i, -⟩ := exists_infinite Set.countable_empty
  obtain ⟨S, s, m, o', o⟩ := Site.exists_large ((Site.eventually_subset a).and ((eventually_on E').and (eventually_on E)))
  obtain ⟨K, _, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit (hyperfilter ℕ) (fun _ => L) fun _ => one_pos
  obtain ⟨φ, k, -, -⟩ := Λ.exists_ext
  let C : Constant K := ⟨⟨φ E', φ E, by simpa [lt_iff_le_not_ge] using l⟩, by simpa, by simpa⟩
  obtain ⟨f⟩ := C.exists_factors s (nonempty_hotel (i.mono m)).some (φ.on_iff.2 o') (φ.on_iff.2 o)
  obtain ⟨L', w, ⟨Γ⟩⟩ := EquivariantLimit.exists_equivariantLimit (hyperfilter ℕ) (fun _ => C.Direct) fun _ => one_pos
  obtain ⟨ψ, k', -, tψ⟩ := Γ.exists_ext
  exact ⟨L', w, ψ.comp (C.ext.comp φ), S, (k'.comp (C.keeps_ext.comp k)).conservative, s, by simpa, by simpa,
    factor_limit Γ tψ (by simpa [lt_iff_le_not_ge] using l) s f⟩

end GaussianFoundations