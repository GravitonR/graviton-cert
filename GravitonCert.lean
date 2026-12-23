import GravitonCert.Core.Boundary
import GravitonCert.Core.Inspect
import GravitonCert.Core.Interval
import GravitonCert.Studies.TimelessGravity
import GravitonCert.Studies.PageWootters
import GravitonCert.Studies.SpinChemistry
import GravitonCert.Studies.CircadianTiming
import GravitonCert.Studies.ObservationWindow
import GravitonCert.Studies.NullConeGravity
import GravitonCert.Studies.GeometricMatter
import GravitonCert.Studies.PostQuantumHQC
import GravitonCert.Studies.QuantumErrorCorrection
import GravitonCert.Studies.PostQuantumAgentAuth
import GravitonCert.Studies.BioQuantumGates
import GravitonCert.Studies.NeuralQuantumAssembly
import GravitonCert.Studies.RelationalTemporalBinding
import GravitonCert.Studies.GodelOntological
import GravitonCert.Studies.AISafetyConstraints
import GravitonCert.Studies.ArrowImpossibility
import GravitonCert.Studies.QECSpacetimeClock
import GravitonCert.Studies.ClassicalQuantumGravity
import GravitonCert.Studies.CQGravityCapacity

namespace GravitonCert

/-- Master registry of all certified Graviton Research Foundation studies. -/
def allStudies : List StudyCertificate := [
  Studies.TimelessGravity.studyCertificate,
  Studies.PageWootters.studyCertificate,
  Studies.SpinChemistry.studyCertificate,
  Studies.CircadianTiming.studyCertificate,
  Studies.ObservationWindow.studyCertificate,
  Studies.NullConeGravity.studyCertificate,
  Studies.GeometricMatter.studyCertificate,
  Studies.PostQuantumHQC.studyCertificate,
  Studies.QuantumErrorCorrection.studyCertificate,
  Studies.PostQuantumAgentAuth.studyCertificate,
  Studies.BioQuantumGates.studyCertificate,
  Studies.NeuralQuantumAssembly.studyCertificate,
  Studies.RelationalTemporalBinding.studyCertificate,
  Studies.GodelOntological.studyCertificate,
  Studies.AISafetyConstraints.studyCertificate,
  Studies.ArrowImpossibility.studyCertificate,
  Studies.QECSpacetimeClock.studyCertificate,
  Studies.ClassicalQuantumGravity.studyCertificate,
  Studies.CQGravityCapacity.studyCertificate
]

end GravitonCert
