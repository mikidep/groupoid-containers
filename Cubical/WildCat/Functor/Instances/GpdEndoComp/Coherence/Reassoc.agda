-- BEGIN VIBE
open import Cubical.Foundations.Prelude

open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero

module Cubical.WildCat.Functor.Instances.GpdEndoComp.Coherence.Reassoc where

open import Cubical.WildCat.Base using (WildCat; _[_,_])
open import Cubical.LU2C.Base hiding (_[_,_])
open import Cubical.LU2C.Instances.Groupoids ℓ-zero

open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws
open import Prelude.Reassoc
open import Cubical.WildCat.AsLU2C.Instances
open NotHGpd


module CompSeq {F F′ F″ G G′ G″ : GpdEndo}
  (α : GpdEndoTrans F F′) (β : GpdEndoTrans G G′)
  (α′ : GpdEndoTrans F′ F″) (β′ : GpdEndoTrans G′ G″) where
  module F = GpdEndo F
  module F′ = GpdEndo F′
  module F″ = GpdEndo F″
  module G = GpdEndo G
  module G′ = GpdEndo G′
  module G″ = GpdEndo G″
  module α = GpdEndoTrans {F = F} {F′} α
  module α′ = GpdEndoTrans {F = F′} {F″} α′
  module β = GpdEndoTrans {F = G} {G′} β
  module β′ = GpdEndoTrans {F = G′} {G″} β′

  open F using (F₀; F₁)
  open F′ using () renaming (F₀ to F′₀; F₁ to F′₁)
  open F″ using () renaming (F₀ to F″₀; F₁ to F″₁)
  open G using () renaming (F₁ to G₁; F₂ to G₂)
  open G′ using () renaming (F₁ to G′₁; F₂ to G′₂)
  open G″ using () renaming (F₁ to G″₁)
  open α using () renaming (N-ob to α₀; N-hom to α□)
  open α′ using () renaming (N-ob to α′₀; N-hom to α′□)
  open β using () renaming (N-ob to β₀; N-hom to β□)
  open β′ using () renaming (N-ob to β′₀; N-hom to β′□)

  module Naturality {x y : WildCat.ob HGpdRaw} (f : HGpdRaw [ x , y ]) where
    -- TODO: check vibe
    reass₂ = reassoc source target refl
      where
      source =
        (↑ (sym (G.F-seq (F₁ f) (α₀ y ⋆ α′₀ y)) ▹ β₀ (F″₀ y))
          ∙′ ↑ (G₂ (α□ f ▹ α′₀ y ∙ α₀ x ◃ α′□ f)) ▹′ β₀ (F″₀ y)
          ∙′ ↑ (G.F-seq (α₀ x ⋆ α′₀ x) (F″₁ f) ▹ β₀ (F″₀ y))
          ∙′ ↑ (G₁ (α₀ x ⋆ α′₀ x) ◃ β□ (F″₁ f))) ▹′ β′₀ (F″₀ y)
        ∙′ (↑ (G.F-seq (α₀ x) (α′₀ x) ▹ β₀ (F″₀ x)) ∙′ ↑ (G₁ (α₀ x) ◃ β□ (α′₀ x))) ▹′ G′₁ (F″₁ f) ▹′ β′₀ (F″₀ y)
        ∙′ ↑ (G₁ (α₀ x) ◃ β₀ (F′₀ x) ◃ G′₁ (α′₀ x) ◃ β′□ (F″₁ f))
      target =
        ((↑ (sym (G.F-seq (F₁ f) (α₀ y ⋆ α′₀ y)) ▹ β₀ (F″₀ y))
            ∙′ ↑ (G₂ (α□ f ▹ α′₀ y ∙ α₀ x ◃ α′□ f)) ▹′ β₀ (F″₀ y)
            ∙′ ↑ (G.F-seq (α₀ x ⋆ α′₀ x) (F″₁ f) ▹ β₀ (F″₀ y))
            ∙′ ↑ (G₁ (α₀ x ⋆ α′₀ x) ◃ β□ (F″₁ f)))
          ∙′ (↑ (G.F-seq (α₀ x) (α′₀ x) ▹ β₀ (F″₀ x)) ∙′ ↑ (G₁ (α₀ x) ◃ β□ (α′₀ x))) ▹′ G′₁ (F″₁ f)) ▹′ β′₀ (F″₀ y)
        ∙′ ↑ (G₁ (α₀ x) ◃ β₀ (F′₀ x) ◃ G′₁ (α′₀ x) ◃ β′□ (F″₁ f))
    -- TODO: check vibe
    reass₃ = reassoc source target refl
      where
      source =
        (G₁ (F₁ f) ◃′ (↑ (G.F-seq (α₀ y) (α′₀ y) ▹ β₀ (F″₀ y)) ∙′ ↑ (G₁ (α₀ y) ◃ β□ (α′₀ y)))
          ∙′ ((↑ (sym (G.F-seq (F₁ f) (α₀ y))) ∙′ ↑ (G₂ (α□ f)) ∙′ ↑ (G.F-seq (α₀ x) (F′₁ f))) ▹′ β₀ (F′₀ y)
              ∙′ ↑ (G₁ (α₀ x) ◃ β□ (F′₁ f))) ▹′ G′₁ (α′₀ y)
          ∙′ G₁ (α₀ x) ◃′ β₀ (F′₀ x) ◃′ (↑ (sym (G′.F-seq (F′₁ f) (α′₀ y))) ∙′ ↑ (G′₂ (α′□ f)) ∙′ ↑ (G′.F-seq (α′₀ x) (F″₁ f)))) ▹′ β′₀ (F″₀ y)
        ∙′ ↑ (G₁ (α₀ x) ◃ β₀ (F′₀ x) ◃ G′₁ (α′₀ x) ◃ β′□ (F″₁ f))
      target =
        G₁ (F₁ f) ◃′ (↑ (G.F-seq (α₀ y) (α′₀ y) ▹ β₀ (F″₀ y) ▹ β′₀ (F″₀ y))
            ∙′ ↑ (G₁ (α₀ y) ◃ β□ (α′₀ y) ▹ β′₀ (F″₀ y)))
        ∙′ ((↑ (sym (G.F-seq (F₁ f) (α₀ y)))
              ∙′ ↑ (G₂ (α□ f))
              ∙′ ↑ (G.F-seq (α₀ x) (F′₁ f))) ▹′ β₀ (F′₀ y)
            ∙′ ↑ (G₁ (α₀ x) ◃ β□ (F′₁ f))) ▹′ (G′₁ (α′₀ y) ⋆ β′₀ (F″₀ y))
        ∙′ (G₁ (α₀ x) ⋆ β₀ (F′₀ x)) ◃′ ((↑ (sym (G′.F-seq (F′₁ f) (α′₀ y)))
                ∙′ ↑ (G′₂ (α′□ f))
                ∙′ ↑ (G′.F-seq (α′₀ x) (F″₁ f))) ▹′ β′₀ (F″₀ y)
              ∙′ ↑ (G′₁ (α′₀ x) ◃ β′□ (F″₁ f)))
-- END VIBE
