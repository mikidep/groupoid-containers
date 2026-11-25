-- BEGIN VIBE
module Cubical.WildCat.Monoidal.Instances.GpdEndo.Assoc.Pasting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Prelude.ExtraGpdLaws
open import Cubical.LU2C.GpdEndo.NatTrans.Base ℓ-zero
open import Cubical.LU2C.Pseudofunctor.NatTrans.Base using (transParts; mkPseudonatTrans)
open import Cubical.Foundations.Path
open import Cubical.WildCat.Functor using (WildFunctor)
open import Cubical.WildCat.Base using (WildCat; _[_,_])
open import Cubical.LU2C.Instances.Groupoids ℓ-zero
open import Cubical.LU2C.GpdEndo.Base ℓ-zero
open import Cubical.LU2C.GpdEndo.NatTrans.Constructions ℓ-zero
open import Cubical.WildCat.AsLU2C.Instances
open import Cubical.WildCat.Functor.Instances.GpdEndoComp.Coherence.Pasting
  using (paste-naturality)
open import Reflection.Reassoc

open NotHGpd

-- TODO: check vibe
map-comparison : ∀ {A B : Type} (map : A → B)
  {a b c d : A} {start end : B}
  (before : start ≡ map a) (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
  (after : map d ≡ end)
  → (before ∙ cong map p) ∙ cong map q ∙ (cong map r ∙ after)
    ≡ before ∙ cong map (p ∙ q ∙ r) ∙ after
map-comparison map before p q r after = reassoc!

-- TODO: check vibe
whisker-pasting : ∀ {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : Type}
  {top : a₀ → a₁} {middle₁ : b₀ → b₁} {middle₂ : c₀ → c₁} {bottom : d₀ → d₁}
  (upper₀ : a₀ → b₀) (lower₀ : b₀ → c₀) (last₁ : c₁ → d₁)
  {upper₁ : a₁ → b₁} {lower₁ : b₁ → c₁} {last₀ : c₀ → d₀}
  (upper-square : top ⋆ upper₁ ≡ upper₀ ⋆ middle₁)
  (lower-square : middle₁ ⋆ lower₁ ≡ lower₀ ⋆ middle₂)
  (last-square : middle₂ ⋆ last₁ ≡ last₀ ⋆ bottom)
  → (upper-square ▹ (lower₁ ⋆ last₁)
      ∙ upper₀ ◃ (lower-square ▹ last₁ ∙ lower₀ ◃ last-square)) ∙ refl
    ≡ (upper-square ▹ lower₁ ∙ upper₀ ◃ lower-square) ▹ last₁
      ∙ (upper₀ ⋆ lower₀) ◃ last-square
whisker-pasting upper₀ lower₀ last₁ upper-square lower-square last-square = reassoc!

module Pasting (H : GpdEndo)
  {a₀ b₀ c₀ a₁ b₁ c₁ : WildCat.ob HGpdRaw}
  (top : HGpdRaw [ a₀ , a₁ ]) (middle : HGpdRaw [ b₀ , b₁ ])
  (bottom : HGpdRaw [ c₀ , c₁ ])
  (upper₀ : HGpdRaw [ a₀ , b₀ ]) (lower₀ : HGpdRaw [ b₀ , c₀ ])
  (upper₁ : HGpdRaw [ a₁ , b₁ ]) (lower₁ : HGpdRaw [ b₁ , c₁ ])
  (upper-square : top ⋆ upper₁ ≡ upper₀ ⋆ middle)
  (lower-square : middle ⋆ lower₁ ≡ lower₀ ⋆ bottom) where

  private module H = GpdEndo H
  open H using () renaming (F₂ to H₂)
  open WildFunctor H.str using () renaming (F-hom to H₁; F-seq to H-seq)

  -- TODO: check vibe
  upper-image = H.F□ {x = a₀} {a₁} {b₁} {b₀}
    {f = top} {upper₁} {upper₀} {middle} upper-square
  -- TODO: check vibe
  lower-image = H.F□ {x = b₀} {b₁} {c₁} {c₀}
    {f = middle} {lower₁} {lower₀} {bottom} lower-square
  -- TODO: check vibe
  pasted-image = H.F□ {x = a₀} {a₁} {c₁} {c₀}
    {f = top} {upper₁ ⋆ lower₁} {upper₀ ⋆ lower₀} {bottom}
    (upper-square ▹ lower₁ ∙ upper₀ ◃ lower-square)

  -- TODO: check vibe
  -- Specialise the naturality of mapped pasting to the identity on H.
  square : Square
    (upper-image ▹ H₁ {b₁} {c₁} lower₁ ∙ H₁ {a₀} {b₀} upper₀ ◃ lower-image)
    pasted-image
    (H₁ {a₀} {a₁} top ◃ sym (H-seq {a₁} {b₁} {c₁} upper₁ lower₁))
    (sym (H-seq {a₀} {b₀} {c₀} upper₀ lower₀) ▹ H₁ {c₀} {c₁} bottom)
  square = symP (compPath→Square (sym comparison))
    where
    opaque
      unfolding GpdEndoTrans.parts mkEndoTrans transParts mkPseudonatTrans idPseudonatTrans
      -- TODO: check vibe
      comparison :
        pasted-image ∙ H-seq {a₀} {b₀} {c₀} upper₀ lower₀ ▹ H₁ {c₀} {c₁} bottom
        ≡ H₁ {a₀} {a₁} top ◃ H-seq {a₁} {b₁} {c₁} upper₁ lower₁
          ∙ upper-image ▹ H₁ {b₁} {c₁} lower₁ ∙ H₁ {a₀} {b₀} upper₀ ◃ lower-image
      comparison =
        pasted-image ∙ H-seq {a₀} {b₀} {c₀} upper₀ lower₀ ▹ H₁ {c₀} {c₁} bottom
            ≡⟨ cong₂ _∙_ (∙l ∙l rUnit (H-seq {a₀} {c₀} {c₁} (upper₀ ⋆ lower₀) bottom))
              (cong (_▹ H₁ {c₀} {c₁} bottom) (rUnit (H-seq {a₀} {b₀} {c₀} upper₀ lower₀))) ⟩
        (sym (H-seq {a₀} {a₁} {c₁} top (upper₁ ⋆ lower₁))
          ∙ H₂ (upper-square ▹ lower₁ ∙ upper₀ ◃ lower-square)
          ∙ H-seq {a₀} {c₀} {c₁} (upper₀ ⋆ lower₀) bottom ∙ refl)
        ∙ (H-seq {a₀} {b₀} {c₀} upper₀ lower₀ ∙ refl) ▹ H₁ {c₀} {c₁} bottom
            ≡⟨ paste-naturality {H} {H} (idPseudonatTrans H)
              {a₀ = a₀} {b₀} {c₀} {a₁} {b₁} {c₁}
              top middle bottom upper₀ lower₀ upper₁ lower₁ upper-square lower-square ⟩
        H₁ {a₀} {a₁} top ◃ (H-seq {a₁} {b₁} {c₁} upper₁ lower₁ ∙ refl)
        ∙ (upper-image ∙ refl) ▹ H₁ {b₁} {c₁} lower₁
        ∙ H₁ {a₀} {b₀} upper₀ ◃ lower-image
            ≡⟨ cong₂ _∙_ (cong (H₁ {a₀} {a₁} top ◃_) (sym (rUnit (H-seq {a₁} {b₁} {c₁} upper₁ lower₁))))
              (∙r cong (_▹ H₁ {b₁} {c₁} lower₁) (sym (rUnit upper-image))) ⟩
        H₁ {a₀} {a₁} top ◃ H-seq {a₁} {b₁} {c₁} upper₁ lower₁
        ∙ upper-image ▹ H₁ {b₁} {c₁} lower₁ ∙ H₁ {a₀} {b₀} upper₀ ◃ lower-image
            ∎
-- END VIBE
