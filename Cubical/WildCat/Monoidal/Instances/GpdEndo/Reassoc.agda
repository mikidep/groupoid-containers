-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.Reassoc where

open import Cubical.Foundations.Prelude
open import Prelude.Reassoc

-- TODO: check vibe
triangle-ob-reassoc : ∀ {ℓ} {A : Type ℓ} {x y z : A}
  (before : y ≡ x) (after : y ≡ z)
  → refl ∙ (sym before ∙ refl ∙ after) ∙ refl
    ≡ ((sym before ∙ refl) ∙ refl ∙ refl ∙ after) ∙ refl
triangle-ob-reassoc before after =
  reassoc
    (refl′ ∙′ (↑ sym before ∙′ refl′ ∙′ ↑ after) ∙′ refl′)
    (((↑ sym before ∙′ refl′) ∙′ refl′ ∙′ refl′ ∙′ ↑ after) ∙′ refl′)
    refl
-- END VIBE
