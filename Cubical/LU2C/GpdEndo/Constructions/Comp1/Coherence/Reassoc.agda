-- BEGIN VIBE
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws
open import Prelude.Reassoc

module Cubical.LU2C.GpdEndo.Constructions.Comp1.Coherence.Reassoc (ℓ : Level) where

open import Cubical.WildCat.Base using (WildCat; _[_,_])
open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ
open import Cubical.LU2C.Instances.Groupoids ℓ
open import Cubical.WildCat.AsLU2C.Instances
  renaming (_⋆_ to infixr 15 _⋆_)

open NotHGpd

-- Post-whiskering preserves the identity and composition coherence of α.
module _ {F F′ : GpdEndo} (α : GpdEndoTrans F F′) (G : GpdEndo) where
  private module F = GpdEndo F
  private module F′ = GpdEndo F′
  private module G = GpdEndo G
  private module α = GpdEndoTrans {F = F} {F′} α

  open F using (F₁)
  open F′ using () renaming (F₁ to F′₁)
  open G using () renaming (F₁ to G₁; F₂ to G₂)
  open α using () renaming (N-ob to α₀; N-hom to α□)

  module Seq {x y z : WildCat.ob HGpdRaw}
    (f : HGpdRaw [ x , y ]) (g : HGpdRaw [ y , z ]) where
    -- TODO: check vibe
    reass₂ = reassoc source target refl
      where
      source target : Term _ _
      source =
        ↑ sym (G.F-seq (F₁ (f ⋆ g)) (α₀ z))
        ∙′ cong′ G₁ (↑ α□ (f ⋆ g))
        ∙′ (cong′ G₁ (α₀ x ◃′ ↑ F′.F-seq f g)
          ∙′ ↑ G.F-seq (α₀ x) (F′₁ f ⋆ F′₁ g))
        ∙′ G₁ (α₀ x) ◃′ ↑ G.F-seq (F′₁ f) (F′₁ g)
      target =
        ↑ sym (G.F-seq (F₁ (f ⋆ g)) (α₀ z))
        ∙′ cong′ G₁ (↑ α□ (f ⋆ g)
          ∙′ α₀ x ◃′ ↑ F′.F-seq f g)
        ∙′ ↑ G.F-seq (α₀ x) (F′₁ f ⋆ F′₁ g)
        ∙′ G₁ (α₀ x) ◃′ ↑ G.F-seq (F′₁ f) (F′₁ g)
-- END VIBE
