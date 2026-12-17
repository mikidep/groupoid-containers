-- BEGIN VIBE
open import Cubical.LU2C.Base using (_[_,_]; module Not2C)
open import Cubical.Foundations.Prelude

import Cubical.LU2C.GpdEndo.Base as Endos
import Cubical.LU2C.GpdEndo.NatTrans.Base as Trans
import Cubical.LU2C.Instances.Groupoids as Groupoids

open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws
open import Reflection.Reassoc
open import Cubical.WildCat.AsLU2C.Instances

-- Paste the two naturality squares, then compare their images under G.
--
-- a₀ ───── top ─────→ a₁
-- │ upper₀           │ upper₁
-- b₀ ──── middle ───→ b₁
-- │ lower₀           │ lower₁
-- c₀ ───── bottom ──→ c₁

module Cubical.WildCat.Functor.Instances.GpdEndoComp.Coherence.Pasting.Interchange3 {ℓ : Level}
  (let open Groupoids ℓ
       open Not2C HGpd
       open Endos ℓ
       open Trans ℓ)
  {G G′ : GpdEndo}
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

-- Use G's associativity and interchange with the upper square.
-- TODO: check vibe
interchange₃ :
    sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
    ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
    ∙ (G.F-seq (upper₀ ⋆ middle) lower₁ ∙ G.F-seq upper₀ middle ▹ G₁ lower₁) ▹ β₀ c₁
    ∙ G₁ upper₀ ◃ G₁ middle ◃ β□ lower₁
    ∙ G₁ upper₀ ◃ β□ middle ▹ G′₁ lower₁
    ∙ G₁ upper₀ ◃ β₀ b₀ ◃ sym (G′.F-seq middle lower₁)
    ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′₂ lower-square
    ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
  ≡ G₁ top ◃ (G.F-seq upper₁ lower₁ ▹ β₀ c₁ ∙ G₁ upper₁ ◃ β□ lower₁)
    ∙ ((sym (G.F-seq top upper₁) ∙ G₂ upper-square ∙ G.F-seq upper₀ middle) ▹ β₀ b₁
        ∙ G₁ upper₀ ◃ β□ middle) ▹ G′₁ lower₁
    ∙ G₁ upper₀ ◃ β₀ b₀ ◃ (sym (G′.F-seq middle lower₁) ∙ G′₂ lower-square ∙ G′.F-seq lower₀ bottom)
interchange₃ =
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ G₂ (upper-square ▹ lower₁) ▹ β₀ c₁
  ∙ (G.F-seq (upper₀ ⋆ middle) lower₁ ∙ G.F-seq upper₀ middle ▹ G₁ lower₁) ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ G₁ middle ◃ β□ lower₁
  ∙ G₁ upper₀ ◃ β□ middle ▹ G′₁ lower₁
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ sym (G′.F-seq middle lower₁)
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′₂ lower-square
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
    ≡⟨ reassoc! ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ (G₂ (upper-square ▹ lower₁) ∙ G.F-seq (upper₀ ⋆ middle) lower₁) ▹ β₀ c₁
  ∙ G.F-seq upper₀ middle ▹ G₁ lower₁ ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ G₁ middle ◃ β□ lower₁
  ∙ G₁ upper₀ ◃ β□ middle ▹ G′₁ lower₁
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ sym (G′.F-seq middle lower₁)
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′₂ lower-square
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
    ≡⟨ ∙l ∙r cong (_▹ β₀ c₁) (sym (G.F-seq-nat {x = a₀} {b₁} {c₁} upper-square refl)) ⟩
  sym (G.F-seq top (upper₁ ⋆ lower₁)) ▹ β₀ c₁
  ∙ (G.F-seq (top ⋆ upper₁) lower₁ ∙ G₂ upper-square ▹ G₁ lower₁) ▹ β₀ c₁
  ∙ G.F-seq upper₀ middle ▹ G₁ lower₁ ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ G₁ middle ◃ β□ lower₁
  ∙ G₁ upper₀ ◃ β□ middle ▹ G′₁ lower₁
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ sym (G′.F-seq middle lower₁)
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′₂ lower-square
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
    ≡⟨ reassoc! ⟩
  (sym (G.F-seq top (upper₁ ⋆ lower₁)) ∙ G.F-seq (top ⋆ upper₁) lower₁) ▹ β₀ c₁
  ∙ G₂ upper-square ▹ G₁ lower₁ ▹ β₀ c₁
  ∙ G.F-seq upper₀ middle ▹ G₁ lower₁ ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ G₁ middle ◃ β□ lower₁
  ∙ G₁ upper₀ ◃ β□ middle ▹ G′₁ lower₁
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ sym (G′.F-seq middle lower₁)
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′₂ lower-square
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
    ≡⟨ ∙r cong (_▹ β₀ c₁)
      (shuffleSymL (shuffleSymR (G.F-Assoc-comp {x = a₀} {a₁} {b₁} {c₁} top upper₁ lower₁)
        ∙ sym (assoc (G.F-seq top (upper₁ ⋆ lower₁))
            (G₁ top ◃ G.F-seq upper₁ lower₁)
            (sym (G.F-seq top upper₁ ▹ G₁ lower₁))))) ⟩
  (G₁ top ◃ G.F-seq upper₁ lower₁ ∙ sym ((G.F-seq top upper₁) ▹ G₁ lower₁)) ▹ β₀ c₁
  ∙ G₂ upper-square ▹ G₁ lower₁ ▹ β₀ c₁
  ∙ G.F-seq upper₀ middle ▹ G₁ lower₁ ▹ β₀ c₁
  ∙ G₁ upper₀ ◃ G₁ middle ◃ β□ lower₁
  ∙ G₁ upper₀ ◃ β□ middle ▹ G′₁ lower₁
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ sym (G′.F-seq middle lower₁)
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′₂ lower-square
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
    ≡⟨ reassoc! ⟩
  G₁ top ◃ G.F-seq upper₁ lower₁ ▹ β₀ c₁
  ∙ ((sym (G.F-seq top upper₁) ∙ G₂ upper-square ∙ G.F-seq upper₀ middle) ▹ G₁ lower₁ ▹ β₀ c₁
      ∙ G₁ upper₀ ◃ G₁ middle ◃ β□ lower₁)
  ∙ G₁ upper₀ ◃ β□ middle ▹ G′₁ lower₁
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ sym (G′.F-seq middle lower₁)
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′₂ lower-square
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
    ≡⟨ ∙l ∙r sym (whisk-interchange (sym (G.F-seq top upper₁) ∙ G₂ upper-square ∙ G.F-seq upper₀ middle) (β□ lower₁)) ⟩
  G₁ top ◃ G.F-seq upper₁ lower₁ ▹ β₀ c₁
  ∙ (G₁ top ◃ G₁ upper₁ ◃ β□ lower₁
      ∙ (sym (G.F-seq top upper₁) ∙ G₂ upper-square ∙ G.F-seq upper₀ middle) ▹ β₀ b₁ ▹ G′₁ lower₁)
  ∙ G₁ upper₀ ◃ β□ middle ▹ G′₁ lower₁
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ sym (G′.F-seq middle lower₁)
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′₂ lower-square
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ G′.F-seq lower₀ bottom
    ≡⟨ reassoc! ⟩
  G₁ top ◃ (G.F-seq upper₁ lower₁ ▹ β₀ c₁ ∙ G₁ upper₁ ◃ β□ lower₁)
  ∙ ((sym (G.F-seq top upper₁) ∙ G₂ upper-square ∙ G.F-seq upper₀ middle) ▹ β₀ b₁
      ∙ G₁ upper₀ ◃ β□ middle) ▹ G′₁ lower₁
  ∙ G₁ upper₀ ◃ β₀ b₀ ◃ (sym (G′.F-seq middle lower₁) ∙ G′₂ lower-square ∙ G′.F-seq lower₀ bottom)
    ∎
-- END VIBE
