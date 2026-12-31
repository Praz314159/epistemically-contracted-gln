import GaussianModel.Foundations.Graphs.Thickness
import GaussianModel.Foundations.Graphs.Heights.Main
import GaussianModel.Foundations.Graphs.Boxes.Main

noncomputable section
namespace GaussianFoundations
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) [MovingDivisors c]

instance [PurePlaces c] [Fibres c] : Graphs c := (Graphs.nonempty c).some

end GaussianFoundations
