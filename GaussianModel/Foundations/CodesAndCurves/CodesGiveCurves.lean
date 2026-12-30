import GaussianModel.Foundations.Curve.GenericPoint
import GaussianModel.Foundations.Defs.Code
import GaussianModel.Foundations.CodesAndCurves.Defs
import GaussianModel.Foundations.Limit.Defs

namespace GaussianFoundations

class CodesGiveCurves : Prop where
  out {Z : Flow} {π : Primes Z} {L : Lin} [World L] (c : Code L π) : c.A.Injective →
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (c' : Code L' π) (X : Curve L' Z),
      X.A = c'.A ∧ (c.Lipschitz → c'.Lipschitz ∧ X.Lipschitz)

end GaussianFoundations
