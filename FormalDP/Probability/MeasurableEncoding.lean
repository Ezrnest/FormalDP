import FormalDP.Probability.RoundProtocol
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Measurable encodings of standard Borel auxiliary spaces

A measurable left inverse permits decoding at every point of the
original space. The decoder is total, including on histories outside
the image of the encoding. This lets us transport kernels without
selecting versions separately at each data distribution.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FormalDP

structure MeasurableEncoding (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  encode : X → Y
  decode : Y → X
  measurable_encode : Measurable encode
  measurable_decode : Measurable decode
  leftInverse : Function.LeftInverse decode encode

namespace MeasurableEncoding

variable {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V]

attribute [fun_prop] measurable_encode measurable_decode

@[simp] theorem decode_encode (e : MeasurableEncoding X Y) (x : X) :
    e.decode (e.encode x) = x := e.leftInverse x

def refl (X : Type*) [MeasurableSpace X] : MeasurableEncoding X X :=
  ⟨id,id,measurable_id,measurable_id,fun _ => rfl⟩

/-- The target lives in the base universe even for a large source. -/
def real (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] :
    MeasurableEncoding X ℝ where
  encode := embeddingReal X
  decode := (measurableEmbedding_embeddingReal X).invFun
  measurable_encode := measurable_embeddingReal X
  measurable_decode := (measurableEmbedding_embeddingReal X).measurable_invFun
  leftInverse := (measurableEmbedding_embeddingReal X).leftInverse_invFun

def prod (e : MeasurableEncoding X Y) (f : MeasurableEncoding U V) :
    MeasurableEncoding (X × U) (Y × V) where
  encode := Prod.map e.encode f.encode
  decode := Prod.map e.decode f.decode
  measurable_encode := e.measurable_encode.prodMap f.measurable_encode
  measurable_decode := e.measurable_decode.prodMap f.measurable_decode
  leftInverse x := Prod.ext (e.leftInverse x.1) (f.leftInverse x.2)

variable {ι : Type*} {A B : ι → Type*} [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]

def pi (e : ∀ i, MeasurableEncoding (A i) (B i)) :
    MeasurableEncoding ((i : ι) → A i) ((i : ι) → B i) where
  encode x i := (e i).encode (x i)
  decode y i := (e i).decode (y i)
  measurable_encode := measurable_pi_lambda _ fun i => (e i).measurable_encode.comp (measurable_pi_apply i)
  measurable_decode := measurable_pi_lambda _ fun i => (e i).measurable_decode.comp (measurable_pi_apply i)
  leftInverse x := funext fun i => (e i).leftInverse (x i)

theorem pi_map [Fintype ι] (e : ∀ i, MeasurableEncoding (A i) (B i))
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).map (pi e).encode = Measure.pi fun i => (μ i).map (e i).encode := by
  haveI prob (i : ι) : IsProbabilityMeasure ((μ i).map (e i).encode) :=
    Measure.isProbabilityMeasure_map (e i).measurable_encode.aemeasurable
  exact Measure.pi_map_pi (μ := μ) (f := fun i => (e i).encode)
    (fun i => (e i).measurable_encode.aemeasurable)

variable (e : MeasurableEncoding X Y) (f : MeasurableEncoding U V)

theorem map_decode (μ : Measure X) : (μ.map e.encode).map e.decode = μ := by
  rw [Measure.map_map e.measurable_decode e.measurable_encode, e.leftInverse.id, Measure.map_id]

theorem map_injective : Function.Injective (Measure.map e.encode) := by
  intro μ ν h
  rw [← e.map_decode μ,h,e.map_decode]

def transfer (K : Kernel X U) : Kernel Y V :=
  (K.comap e.decode e.measurable_decode).map f.encode

instance (K : Kernel X U) [IsMarkovKernel K] : IsMarkovKernel (e.transfer f K) :=
  Kernel.IsMarkovKernel.map _ f.measurable_encode

theorem transfer_apply (K : Kernel X U) (x : X) :
    e.transfer f K (e.encode x) = (K x).map f.encode := by
  rw [transfer,Kernel.map_apply _ f.measurable_encode,Kernel.comap_apply,decode_encode]

theorem bind_map (K : Kernel X U) (L : Kernel Y V)
    (h : ∀ x, L (e.encode x) = (K x).map f.encode) (μ : Measure X) :
    (μ.map e.encode).bind L = (μ.bind K).map f.encode := by
  rw [bind_map_input _ _ e.measurable_encode _ L.measurable,
    map_bind_output _ _ K.measurable _ f.measurable_encode]
  exact congrArg μ.bind (funext h)

theorem transfer_bind (K : Kernel X U) (μ : Measure X) :
    (μ.map e.encode).bind (e.transfer f K) = (μ.bind K).map f.encode :=
  e.bind_map f K _ (e.transfer_apply f K) μ

end MeasurableEncoding
end FormalDP
end
