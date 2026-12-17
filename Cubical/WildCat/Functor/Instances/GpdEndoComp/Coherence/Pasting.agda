-- BEGIN VIBE
open import Cubical.LU2C.Base using (_[_,_]; module Not2C)
open import Cubical.Foundations.Prelude

module Cubical.WildCat.Functor.Instances.GpdEndoComp.Coherence.Pasting 
  {ℓ : Level} where

open import Cubical.LU2C.GpdEndo.Base ℓ
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ

open import Cubical.WildCat.Base using (WildCat)
open import Cubical.LU2C.Instances.Groupoids ℓ

open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws
open import Cubical.WildCat.AsLU2C.Instances
open Not2C HGpd

-- Paste the two naturality squares, then compare their images under G.
--
-- a₀ ───── top ─────→ a₁
-- │ upper₀           │ upper₁
-- b₀ ──── middle ───→ b₁
-- │ lower₀           │ lower₁
-- c₀ ───── bottom ──→ c₁

private
  module Interchange {G G′ : GpdEndo}
    (β : GpdEndoTrans G G′)
    {a₀ b₀ c₀ a₁ b₁ c₁ : hGpd}
    (top : HGpd [ a₀ , a₁ ]) (middle : HGpd [ b₀ , b₁ ])
    (bottom : HGpd [ c₀ , c₁ ])
    (upper₀ : HGpd [ a₀ , b₀ ]) (lower₀ : HGpd [ b₀ , c₀ ])
    (upper₁ : HGpd [ a₁ , b₁ ]) (lower₁ : HGpd [ b₁ , c₁ ])
    (upper-square : top ⋆ upper₁ ≡ upper₀ ⋆ middle)
    (lower-square : middle ⋆ lower₁ ≡ lower₀ ⋆ bottom) where

    module G = GpdEndo G
    module G′ = GpdEndo G′
    module β = GpdEndoTrans {F = G} {G′} β
    open G using () renaming (F₁ to G₁; F₂ to G₂)
    open G′ using () renaming (F₁ to G′₁; F₂ to G′₂)
    open β using () renaming (N-ob to β₀; N-hom to β□)
    open import Cubical.WildCat.AsLU2C.NaturalTransformation.Properties
      {F = G.str} {G = G′.str} using (N-hom-nat)

    -- Keep the three macro-heavy parts separately cacheable.
    open import Cubical.WildCat.Functor.Instances.GpdEndoComp.Coherence.Pasting.Interchange1
      {ℓ} {G} {G′} β {a₀} {b₀} {c₀} {a₁} {b₁} {c₁}
      top middle bottom upper₀ lower₀ upper₁ lower₁ upper-square lower-square
      using (interchange₁)
    open import Cubical.WildCat.Functor.Instances.GpdEndoComp.Coherence.Pasting.Interchange2
      {ℓ} {G} {G′} β {a₀} {b₀} {c₀} {a₁} {b₁} {c₁}
      top middle bottom upper₀ lower₀ upper₁ lower₁ upper-square lower-square
      using (interchange₂)
    open import Cubical.WildCat.Functor.Instances.GpdEndoComp.Coherence.Pasting.Interchange3
      {ℓ} {G} {G′} β {a₀} {b₀} {c₀} {a₁} {b₁} {c₁}
      top middle bottom upper₀ lower₀ upper₁ lower₁ upper-square lower-square
      using (interchange₃)

    interchange :
        (sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
          ∙ G₂ (upper-square ▹ lower₁ ∙ upper₀ ◃ lower-square) ▹ β₀ c₁
          ∙ G.F-seq (upper₀ ⋆ lower₀) bottom ▹ β₀ c₁
          ∙ G₁ (upper₀ ⋆ lower₀) ◃ β□ bottom)
        ∙ (G.F-seq upper₀ lower₀ ▹ β₀ c₀ ∙ G₁ upper₀ ◃ β□ lower₀) ▹ G′₁ bottom
      ≡ G₁ top ◃ (G.F-seq upper₁ lower₁ ▹ β₀ c₁ ∙ G₁ upper₁ ◃ β□ lower₁)
        ∙ ((sym (G.F-seq top upper₁) ∙ G₂ upper-square ∙ G.F-seq upper₀ middle) ▹ β₀ b₁
            ∙ G₁ upper₀ ◃ β□ middle) ▹ G′₁ lower₁
        ∙ G₁ upper₀ ◃ β₀ b₀ ◃ (sym (G′.F-seq middle lower₁) ∙ G′₂ lower-square ∙ G′.F-seq lower₀ bottom)
    interchange = interchange₁ ∙ interchange₂ ∙ interchange₃

-- Also used for the associator's naturality square.
paste-naturality = Interchange.interchange

-- END VIBE
