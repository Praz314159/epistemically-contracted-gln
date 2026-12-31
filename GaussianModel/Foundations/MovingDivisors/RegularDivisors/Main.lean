import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Quantile
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Length

namespace GaussianFoundations
open Vanishing

instance (L : Lin) [World L] [Sheaves L] [Places L] : RegularDivisors L where
  mul := Vanishing.mul
  sup h h' := (sup_inf h h').1
  inf h h' := (sup_inf h h').2
  sorted _ := ⟨_, fun _ _ l h => tendsTo_sorted h l⟩
  regularLaws C := regularLaws C _
  vanLaws σ := ⟨tendsto_Γ, const_van σ, on_van σ, van_congr σ, comap_van σ, rk_van σ, rk_van_inf_T σ, van_sup σ, excess_vanishing_le_integral σ, excess_le_lenMod σ,
    lenMod_le σ, layer σ⟩

end GaussianFoundations
