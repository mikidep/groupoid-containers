-- BEGIN VIBE
module Prelude.Shapes.Pentagon where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (congFunct; lUnit)

-- TODO: check vibe
constant-pentagon : ∀ {ℓA} {A : Type ℓA} (a : A)
  → refl {x = a} ∙ refl ∙ refl ≡ refl ∙ refl
constant-pentagon _ = cong (refl ∙_) (sym (lUnit refl))

-- TODO: check vibe
map-pentagon : ∀ {ℓA ℓB} {A : Type ℓA} {B : Type ℓB}
  (N : A → B) {a b c d e : A}
  (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : a ≡ e) (t : e ≡ d)
  → cong N p ∙ cong N q ∙ cong N r ≡ cong N s ∙ cong N t
  → cong N (p ∙ q ∙ r) ≡ cong N (s ∙ t)
map-pentagon N p q r s t flat =
  cong N (p ∙ q ∙ r)
    ≡⟨ congFunct N p (q ∙ r) ⟩
  cong N p ∙ cong N (q ∙ r)
    ≡⟨ cong (cong N p ∙_) (congFunct N q r) ⟩
  cong N p ∙ cong N q ∙ cong N r
    ≡⟨ flat ⟩
  cong N s ∙ cong N t
    ≡⟨ sym (congFunct N s t) ⟩
  cong N (s ∙ t)
    ∎

-- TODO: check vibe
funExtPentagon : ∀ {ℓA ℓB} {A : Type ℓA} {B : A → Type ℓB}
  {a b c d e : (x : A) → B x}
  {p : a ≡ b} {q : b ≡ c} {r : c ≡ d} {s : a ≡ e} {t : e ≡ d}
  → ((x : A) → (λ i → p i x) ∙ (λ i → q i x) ∙ (λ i → r i x)
              ≡ (λ i → s i x) ∙ (λ i → t i x))
  → p ∙ q ∙ r ≡ s ∙ t
funExtPentagon pentagon i j x = pentagon x i j
-- END VIBE
