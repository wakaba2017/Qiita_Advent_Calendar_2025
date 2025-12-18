import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Defs

/-- 「モノイド M に右吸収元が存在する」という命題 -/
def has_right_absorber (M : Type _) [Monoid M] : Prop :=
  ∃ f : M, ∀ g : M, f * g = f  -- * はモノイド M の演算

/--  任意のモノイド M と N、およびそれらの間のモノイド準同型 φ が全単射であるならば、has_right_absorber M ↔ has_right_absorber N が成り立つ。 -/
theorem right_absorber_preserved_by_iso
  {M N : Type _} [Monoid M] [Monoid N] (φ : M →* N)
  (hφ : Function.Bijective φ) :
  has_right_absorber M ↔ has_right_absorber N := by

  unfold has_right_absorber
  unfold Function.Bijective at hφ
  unfold Function.Injective at hφ
  unfold Function.Surjective at hφ

  guard_hyp hφ : (∀ ⦃a₁ a₂ : M⦄, φ a₁ = φ a₂ → a₁ = a₂) ∧ ∀ (b : N), ∃ a, φ a = b

  constructor
  · -- → 方向：M に右吸収元があれば、N にもある
    intro h; obtain ⟨ra_M, h_ra_M⟩ := h  -- 注：ra_M は M の右吸収元

    guard_hyp h_ra_M : ∀ (g : M), ra_M * g = ra_M  -- ra_M は M の右吸収元であることを示す命題
    guard_target =ₛ ∃ f, ∀ (g : N), f * g = f  -- N の右吸収元の存在を示す命題

    exists φ ra_M  -- 注：φ ra_M は N の元

    guard_target =ₛ ∀ (g : N), φ ra_M * g = φ ra_M

    intro g_N  -- 注：g_N は N の元 (自由変数)

    guard_target =ₛ φ ra_M * g_N = φ ra_M

    obtain ⟨g_M, h_g_M⟩ := hφ.right g_N -- φ は全射なので φ g_M = g_N となる g_M が存在 (注：g_M は M の元)

    guard_hyp h_g_M : φ g_M = g_N

    calc
    _ = φ ra_M * g_N   := by rfl  -- 最初の左辺
    _ = φ ra_M * φ g_M := by rw [← h_g_M]  -- φ が全射であることにより
    _ = φ (ra_M * g_M) := by rw [← φ.map_mul]  -- 準同型写像の性質により
    _ = φ ra_M         := by rw [h_ra_M g_M]  -- M の右吸収元の性質により右辺と等しくなった

  · -- ← 方向：N に右吸収元があれば、M にもある
    intro h; obtain ⟨ra_N, h_ra_N⟩ := h  -- ra_N は N の右吸収元

    guard_hyp h_ra_N : ∀ (g : N), ra_N * g = ra_N  -- ra_N は N の右吸収元であることを示す命題
    guard_target =ₛ ∃ f, ∀ (g : M), f * g = f  -- M の右吸収元の存在を示す命題

    obtain ⟨f_M, h_f_M⟩ := hφ.right ra_N -- φ は全射なので φ f_M = ra_N となる f_M が存在 (注：f_M は M の元)

    guard_hyp h_f_M : φ f_M = ra_N

    exists f_M  -- 注：f_M は M の元

    guard_target =ₛ ∀ (g : M), f_M * g = f_M

    intro g_M  -- 注：g_M は M の元 (自由変数)

    guard_target =ₛ f_M * g_M = f_M

    apply hφ.left  -- φ は単射なので φ (f_M * g_M) = φ f_M なら f_M * g_M = f となる

    guard_target =ₛ φ (f_M * g_M) = φ f_M

    calc
    _ = φ (f_M * g_M) := by rfl  -- 最初の左辺
    _ = φ f_M * φ g_M := by rw [φ.map_mul]  -- 準同型写像の性質により
    _ = ra_N * φ g_M  := by rw [h_f_M]  -- φ が全射であることにより
    _ = ra_N          := by rw [h_ra_N (φ g_M)]  -- N の右吸収元の性質により
    _ = φ f_M         := by rw [← h_f_M]  -- 書き替えにより右辺と等しくなった
